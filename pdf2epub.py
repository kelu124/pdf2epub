#!/usr/bin/env python3
"""
pdf2epub.py - Convertit un PDF de type « livre » en EPUB 3 redimensionnable.

    pip install pymupdf pillow fonttools
    python pdf2epub.py livre.pdf [-o livre.epub] [-c reglages.json]

Ce que fait le script :
  * supprime en-têtes courants et numéros de page (conservés comme repères EPUB) ;
  * recolle les paragraphes coupés par une ligne, une page ou une page de citation,
    et retire les césures de fin de ligne ;
  * conserve gras, italique, exposants (liés à la bibliographie), titres, listes,
    texte barré, et les polices décoratives du PDF ;
  * reconnaît les alinéas en retrait, les vers, les listes à puces ;
  * convertit en images les pages dessinées, en réunissant les doubles pages ;
  * reconstruit une table des matières cliquable à partir des signets du PDF
    ou, à défaut, du sommaire imprimé.

Le fichier de réglages (facultatif) contient ce qu'on ne peut pas deviner :
  titre, auteurs, langue, editeur, isbn
  polices_citation : polices des citations en exergue, ex. ["Mumsies"]
  pivoter          : pages PDF dessinées à l'envers, ex. [144]
  alt              : texte alternatif des images, par page PDF, ex. {"9": "Contents"}
  mots_composes    : mots dont le trait d'union tombe en fin de ligne, ex. ["well-oiled"]
  remplacements    : corrections de texte, ex. {"m ake": "make"}

Limites : une seule colonne de texte ; les notes de bas de page ne sont pas gérées ;
un PDF scanné (sans texte) doit d'abord passer par un OCR.
"""
import argparse
import difflib
import html
import io
import json
import re
import sys
import uuid
import zipfile
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

import pymupdf
from PIL import Image, ImageChops

esc = html.escape
DPI = 200


# ---------------------------------------------------------------- lecture

class Line:
    """Une ligne de texte : fragments (texte, gras, italique, exposant)."""

    def __init__(self, spans, bbox, y, angle):
        self.spans, self.y, self.angle = spans, y, angle
        self.x0, self.y0, self.x1, self.y1 = bbox
        self.text = "".join(s["text"] for s in spans)
        solid = [s for s in spans if visible(s)]
        self.first, self.last = solid[0], solid[-1]
        self.size = max(s["size"] for s in solid)
        # police dominante, en nombre de caractères
        c = Counter()
        for s in solid:
            c[(s["font"], round(s["size"], 1))] += len(s["text"].strip())
        (self.font, self.main_size), _ = c.most_common(1)[0]


def visible(s):
    return bool(s["text"].replace("\xad", "").strip())


def is_bold(s):
    return bool(s["flags"] & 16) or "bold" in s["font"].lower()


def is_italic(s):
    return bool(s["flags"] & 2) or "italic" in s["font"].lower()


def read_lines(page):
    """Lignes de la page dans l'ordre de lecture, pages à l'envers redressées."""
    raw = []
    gotos = [(l["from"], l["page"]) for l in page.get_links()
             if l["kind"] in (pymupdf.LINK_GOTO, pymupdf.LINK_NAMED)
             and isinstance(l.get("page"), int) and l["page"] >= 0]
    for b in page.get_text("dict")["blocks"]:
        for l in b.get("lines", []):
            spans = [s for s in l["spans"] if s["text"]]
            for s in spans:
                x, y = (s["bbox"][0] + s["bbox"][2]) / 2, (s["bbox"][1] + s["bbox"][3]) / 2
                s["goto"] = next((p for q, p in gotos if q.contains((x, y))), None)
            if any(visible(s) for s in spans):
                raw.append((spans, l["bbox"], spans[0]["origin"][1], l["dir"]))
    turned = [r for r in raw if r[3][0] < -.9]
    if turned:                      # symétrie centrale du bloc imprimé à l'envers
        sx = min(r[1][0] for r in turned) + max(r[1][2] for r in turned)
        sy = min(r[1][1] for r in turned) + max(r[1][3] for r in turned)
        raw = [r for r in raw if r[3][0] >= -.9] + [
            (s, (sx - b[2], sy - b[3], sx - b[0], sy - b[1]), sy - y, (1, 0))
            for s, b, y, _ in turned]
    raw.sort(key=lambda r: (round(r[2]), r[1][0]))
    out = []
    pairs = len({round(p[2]) for p, q in zip(raw, raw[1:]) if abs(p[2] - q[2]) < 1})
    for spans, b, y, d in raw:            # (au-delà de 8 rangées, ce sont des colonnes)
        if pairs <= 8 and out and d[0] > .99 and out[-1][3][0] > .99 and abs(out[-1][2] - y) < 1:
            p = out[-1]                          # « Auteur :   Nom », « •   texte »
            gap = b[0] - p[1][2]
            a, z = p[0][-1], spans[0]
            if 0 <= gap < 60 and abs(a["size"] - z["size"]) < .5:
                sep = dict(z, text=" ")
                box = (p[1][0], min(p[1][1], b[1]), b[2], max(p[1][3], b[3]))
                out[-1] = (p[0] + [sep] + spans, box, p[2], p[3])
                continue
        out.append((spans, b, y, d))
    return [Line(s, b, y, d[1]) for s, b, y, d in out]


class Book:
    def __init__(self, path, cfg):
        self.doc = pymupdf.open(path)
        self.cfg = cfg
        self.quote_fonts = set(cfg.get("polices_citation", []))
        self.rotate = set(cfg.get("pivoter", []))
        self.alt = {int(k): v for k, v in cfg.get("alt", {}).items()}
        self.pages = [read_lines(p) for p in self.doc]
        self.n = len(self.pages)
        self.measure()
        self.strip_running()
        self.find_vocab()
        self.kind = [self.page_kind(i) for i in range(self.n)]
        self.find_toc()

    def measure(self):
        sizes = Counter()
        for ls in self.pages:
            for l in ls:
                sizes[(l.font, l.main_size)] += len(l.text)
        if not sizes:
            sys.exit("Aucun texte dans ce PDF : passez-le d'abord par un OCR.")
        (self.body_font, self.body), _ = sizes.most_common(1)[0]
        body = [l for ls in self.pages for l in ls
                if (l.font, l.main_size) == (self.body_font, self.body)]
        self.col = Counter(round(l.x1 - l.x0) for l in body).most_common(1)[0][0]
        self.right = Counter(round(l.x1) for l in body).most_common(1)[0][0]
        # alinéas marqués par un retrait de première ligne ?
        x0 = Counter((n, round(l.x0)) for n, ls in enumerate(self.pages) for l in ls
                     if (l.font, l.main_size) == (self.body_font, self.body))
        mode = {}
        for (n, x), c in x0.items():
            if c > mode.get(n, (0, 0))[0]:
                mode[n] = (c, x)
        shifts = Counter()
        for (n, x), c in x0.items():
            if 6 < x - mode[n][1] < 45:
                shifts[x - mode[n][1]] += c
        step, count = shifts.most_common(1)[0] if shifts else (0, 0)
        self.indent = step if count > len(body) * .03 else 0
        big = [l for ls in self.pages for l in ls if l.main_size >= self.body * 2]
        self.has_big = len(big) > 3
        gaps = Counter()
        for ls in self.pages:
            for a, b in zip(ls, ls[1:]):
                if a.main_size == b.main_size == self.body:
                    gaps[round(b.y - a.y, 1)] += 1
        self.lead = gaps.most_common(1)[0][0]
        self.top = Counter(round(ls[k].y) for ls in self.pages for k in [1]
                           if len(ls) > 5 and ls[1].main_size == self.body
                           ).most_common(1)
        self.top = self.top[0][0] if self.top else 0

    def strip_running(self):
        """Retire numéros de page et en-têtes répétés."""
        self.label = {}
        heads, bands = Counter(), Counter()
        band = lambda l: (round(l.y), l.font, l.main_size)
        for i, ls in enumerate(self.pages):
            h = self.doc[i].rect.height
            for l in ls:
                if l.y < h * .11 and l.main_size < self.body:
                    heads[l.text.strip()] += 1
                if l.y < h * .11 and (l.font, l.main_size) != (self.body_font, self.body):
                    bands[band(l)] += 1
        often = max(4, self.n * .1)
        for i, ls in enumerate(self.pages):
            h, keep = self.doc[i].rect.height, []
            for l in ls:
                t = l.text.strip()
                alone = not any(o is not l and abs(o.y - l.y) < 1 for o in ls)
                if re.fullmatch(r"\d{1,4}", t) and alone and (l.y > h * .85 or l.y < h * .1):
                    self.label[i] = int(t)
                elif re.fullmatch(r"[ivxlc]+", t) and l.y > h * .85:
                    pass
                elif l.y < h * .11 and (heads[t] > 1 or bands[band(l)] >= often):
                    pass
                elif l.size < self.body * .7 and l.x0 > self.right + 15:
                    pass                         # numéros d'une autre édition, en marge
                else:
                    keep.append(l)
            self.pages[i] = keep
        off = Counter(i - n for i, n in self.label.items()).most_common(1)
        self.offset = off[0][0] if off else 0

    def find_vocab(self):
        """Vocabulaire du livre, pour décider du sort des traits d'union."""
        self.words, self.compounds = Counter(), Counter()
        cut = False
        for ls in self.pages:
            for l in ls:
                t = l.text.lower().replace("\xad", "").strip()
                if cut:                       # fragment de mot coupé : à ignorer
                    t = re.sub(r"^[^\W\d_]+", "", t)
                cut = bool(re.search(r"\w-$", t))
                if cut:
                    t = re.sub(r"[^\W\d_]+-$", "", t)
                self.words.update(re.findall(r"[^\W\d_]+", t))
                self.compounds.update(re.findall(r"[^\W\d_]+-[^\W\d_]+", t))

    def page_kind(self, i):
        page, lines = self.doc[i], self.pages[i]
        draws = [d for d in page.get_drawings()
                 if d["type"] != "s" and min(d["rect"].width, d["rect"].height) > 3]
        imgs = page.get_images()
        text = sum(len(l.text.strip()) for l in lines)
        if not lines and not draws and not imgs:
            return "blank"
        if i == 0:
            return "cover"
        if (draws or imgs) and text < 40:
            return "art"
        if len(draws) + len(imgs) * 20 > 50:
            return "mixed"
        return "text"

    def find_toc(self):
        """Repère le sommaire imprimé : beaucoup de lignes finissant par un numéro."""
        self.toc_page, self.toc = None, []
        self.marks = {}                          # signets du PDF : page -> titre
        for lv, title, p in self.doc.get_toc():
            if lv == 1 and p > 1:
                self.marks.setdefault(p - 1, title.strip())
        for i in range(min(self.n, 30)):
            nums = [l for l in self.pages[i]
                    if re.search(r"(^|\s)\d{1,4}\s*$", l.text) and l.x1 > self.col]
            if len(nums) < 5 or self.kind[i] != "text":
                continue
            self.toc_page = i
            for l in self.pages[i]:
                t = re.sub(r"\s+", " ", l.text).strip()
                m = re.fullmatch(r"(?:(\d{1,2})\s)?(.*?)\s?(\d{1,4})?", t)
                num, txt, pg = m.groups()
                same = self.toc and abs(self.toc[-1]["y"] - l.y) < 4
                if not same and l.main_size <= self.body * 1.4:
                    self.toc.append(dict(num="", small="", big="", page=None, y=l.y))
                if not self.toc:
                    continue
                e = self.toc[-1]
                if re.fullmatch(r"\d{1,2}", t) and l.x0 < self.col / 2:
                    e["num"] = t
                    continue
                e["num"] = num or e["num"]
                if pg:
                    e["page"] = int(pg) + self.offset
                if l.main_size > self.body * 1.4:
                    e["big"] += txt
                else:
                    e["small"] += txt
            self.toc = [e for e in self.toc if e["page"] is not None]
            for e in self.toc:
                if e["page"] not in self.marks:
                    self.snap(e)
            return

    def snap(self, e):
        """Les numéros du sommaire imprimé peuvent être faux : on recale chaque
        entrée sur la page voisine dont le titre lui ressemble le plus."""
        def norm(t):
            return re.sub(r"\W+", "", t).lower()

        want, best = norm(e["small"] + e["big"]), (.6, 0, e["page"])
        for i in range(max(self.toc_page + 1, e["page"] - 4), min(self.n, e["page"] + 5)):
            if self.kind[i] == "art":
                continue
            title = norm("".join(l.text for l in self.pages[i]
                                 if l.font != self.body_font and l.main_size >= self.body * 2))
            title = re.sub(r"^chapter\d+", "", title)
            score = difflib.SequenceMatcher(None, want, title).ratio()
            best = max(best, (score, -abs(i - e["page"]), i))
        if best[2] != e["page"]:
            print(f"  sommaire : « {e['small']} {e['big']} » recalé de la page "
                  f"{e['page'] - self.offset} à {best[2] - self.offset}")
        e["page"] = best[2]

    # ------------------------------------------------------------ images

    def render(self, i, clip=None):
        page = self.doc[i]
        pm = page.get_pixmap(dpi=DPI, clip=clip)
        im = Image.frombytes("RGB", (pm.width, pm.height), pm.samples)
        return im.rotate(180) if i + 1 in self.rotate else im

    def art(self, first, last=None):
        """Image d'une page dessinée, ou d'une double page réunie."""
        def bbox(im):
            return ImageChops.difference(
                im, Image.new("RGB", im.size, "white")).point(
                lambda v: 255 if v > 24 else 0).getbbox() or (0, 0, *im.size)

        clip = [None, None]
        mixed = last if last is not None else first
        if self.kind[mixed] == "mixed":
            r = pymupdf.Rect()
            for d in self.doc[mixed].get_drawings():
                r |= d["rect"]
            r = (r + (0, -4, 0, 4)) & self.doc[mixed].rect
            r = pymupdf.Rect(0, r.y0, self.doc[mixed].rect.x1, r.y1)
            clip = [r, r]
        im = self.render(first, clip[0])
        if last is not None:
            b = self.render(last, clip[1])
            # marge intérieure réduite à 18 pt ; aucune pour un dessin continu
            gap = 0 if clip[0] else int(DPI / 72 * 9)
            im = im.crop((0, 0, min(im.width, bbox(im)[2] + gap), im.height))
            b = b.crop((max(0, bbox(b)[0] - gap), 0, b.width, b.height))
            out = Image.new("RGB", (im.width + b.width, max(im.height, b.height)), "white")
            out.paste(im, (0, 0))
            out.paste(b, (im.width, 0))
            im = out
        x0, y0, x1, y1 = bbox(im)
        return im.crop((max(0, x0 - 10), max(0, y0 - 10),
                        min(im.width, x1 + 10), min(im.height, y1 + 10)))


def encode(im, photo):
    buf = io.BytesIO()
    if photo:
        im.convert("L" if is_gray(im) else "RGB").save(buf, "JPEG", quality=85)
        return buf.getvalue(), "jpg"
    if is_gray(im):
        im = im.convert("L").quantize(16)
    im.save(buf, "PNG")
    return buf.getvalue(), "png"


def is_gray(im):
    r, g, b = im.resize((200, 200)).split()
    return max(ImageChops.difference(r, g).getextrema()[1],
               ImageChops.difference(g, b).getextrema()[1]) < 16


# -------------------------------------------------- reconstruction du texte

def runs_of(line, body):
    out = []
    for s in line.spans:
        t = re.sub(r"[\t\xa0\u2006\u200a ]+", " ", s["text"]).replace("\xad", "")
        if t:
            sup = s["size"] < body * .7 and bool(re.fullmatch(r"[\d ,]+", t))
            out.append([t, is_bold(s), is_italic(s), sup, s.get("goto")])
    return out


def ends_open(text):
    return not re.search(r"[.!?:…][\"'”’)\d ]*$", text)


class Builder:
    def __init__(self, book):
        self.b = book
        self.chapters = []
        self.images = []
        self.seen = {}            # images déjà enregistrées, par référence PDF
        self.ragged, self.left = False, 0
        self.flow = None          # dernier bloc de texte courant
        self.title_of = {}        # titres donnés par les signets
        self.pending = []         # repères de page en attente

    def chapter(self):
        self.chapters.append([])
        self.flow = None

    def add(self, kind, **kw):
        if not self.chapters:
            self.chapter()
        el = dict(kind=kind, **kw)
        if self.pending:
            el["marks"], self.pending = self.pending, []
        self.chapters[-1].append(el)
        return el

    def join(self, el, line):
        """Ajoute une ligne à un bloc en gérant la césure."""
        runs, new = el["runs"], runs_of(line, self.b.body)
        last = runs[-1][0].rstrip() if not runs[-1][3] else runs[-1][0]
        tail = "".join(r[0] or "" for r in runs[-3:]).rstrip()
        m = re.search(r"([^\W\d_]+)-$", tail)
        head = re.match(r"\s*([^\W\d_]+)", "".join(r[0] for r in new))
        if el["end"][0].text.rstrip().endswith("\xad"):        # césure conditionnelle
            runs[-1][0] = last
            new[0][0] = new[0][0].lstrip()
        elif m and head and head[1][0].islower():
            a, z = m[1].lower(), head[1].lower()
            pair = f"{a}-{z}"
            keep = (self.b.compounds[pair] > self.b.words[a + z]
                    or pair in self.b.cfg.get("mots_composes", [])
                    or a == "self" and len(z) > 4 and not self.b.words[a + z]
                    or self.b.words[a] and self.b.words[z]       # ex. « one-size- | fits »
                    and re.search(r"\w-[^\W\d_]+-$", tail)
                    or re.match(r"\s*[^\W\d_]+-\w", "".join(r[0] for r in new))
                    and self.b.words[a] and self.b.words[z] and not self.b.words[a + z])
            runs[-1][0] = last if keep else last[:-1]
            new[0][0] = new[0][0].lstrip()
        elif re.search(r"[\w/]-$|—$|/$", tail):
            runs[-1][0] = last
            new[0][0] = new[0][0].lstrip()
        elif not runs[-1][0].endswith(" "):
            runs.append([" ", runs[-1][1] and new[0][1], runs[-1][2] and new[0][2], False, None])
        if self.pending:
            runs.append([None, self.pending])
            self.pending = []
        runs.extend(new)

    # ---- classement des lignes

    def classify(self, l):
        b = self.b
        if l.font in b.quote_fonts:
            if l.main_size >= b.body * 2:
                return "quote"
            return "small"
        if abs(l.angle) > .05:
            return "sign"
        if l.font != b.body_font and l.main_size >= b.body * 1.4:
            return "head"
        if l.main_size >= b.body * 1.25 or is_bold(l.first) and l.main_size >= b.body * 1.08:
            return "head"
        f = l.first
        mark = f["text"].strip()
        if re.match(r"\s*[•▪◦‣]\s", l.text):
            return "bullet"
        if f["font"] != b.body_font and f["size"] >= b.body * 1.4 and len(mark) <= 2:
            return "item"
        if is_bold(f) and f["size"] < b.body and re.fullmatch(r"\d{1,3}", mark):
            return "ref"
        return "body"

    def heading(self, group, start):
        b = self.b
        big = max(l.size for l in group)
        level = 1 if start else 2 if big >= b.body * 2 or not b.has_big else 3
        centred = all(self.centred(l) for l in group)
        lines = []
        for l in group:
            parts = [(re.sub(r"\s+", " ", s["text"].replace("\xad", "")), s["size"] < big * .75)
                     for s in l.spans if visible(s)]
            if lines and parts[0][1] == lines[-1][-1][1] and level != 1:
                lines[-1].extend([(" ", parts[0][1])] + parts)
            else:
                lines.append(parts)
        if level == 1 and len(lines) > 1 and not lines[0][0][1]:
            lines = [[(t, False) for t, _ in l] for l in lines]
        self.add("head", level=level, lines=lines, centred=centred,
                 sizes=[l.size / big for l in group])
        self.flow = None

    def centred(self, l):
        b = self.b
        a, z = l.x0 - (b.right - b.col), b.right - l.x1
        return b.indent and a > 8 and abs(a - z) < 6

    def verse(self, l, left, right):
        """Vers ou citation en retrait : décalé plus qu'un alinéa et plus court."""
        shift = l.x0 - left
        return bool(self.b.indent and shift > self.b.indent * 1.5 and l.x1 < right - 15)

    def pictures(self, i):
        """Images posées dans une page de texte, avec leur hauteur."""
        page, out = self.b.doc[i], []
        for im in page.get_images():
            for r in page.get_image_rects(im[0]):
                if r.width > 30 and r.height > 15:
                    out.append((r.y0, im[0], r))
        return sorted(out, key=lambda x: x[0])

    def names(self, page, lines):
        """Liste sur plusieurs colonnes, avec les noms barrés."""
        rules = [d["rect"] for d in page.get_drawings()
                 if d["rect"].height < 2 and d["rect"].width > 8]
        cols = defaultdict(list)
        for l in lines:
            cols[round(l.x0 / 10)].append(l)
        items = []
        for c in sorted(cols):
            for l in cols[c]:
                hit = any(l.y0 < r.y0 < l.y1 and abs(r.x0 - l.x0) < 6
                          and abs(r.y0 - l.y) < l.size * .6 for r in rules)
                items.append((l.text.replace("\xa0", " ").strip(), hit))
        prev = self.chapters[-1][-1] if self.chapters and self.chapters[-1] else None
        if prev and prev["kind"] == "names":
            prev["items"] += items
            prev["marks"] = prev.get("marks", []) + self.pending
            self.pending = []
        else:
            self.add("names", items=items)
        self.flow = None

    def text_page(self, i, start):
        b, lines = self.b, self.b.pages[i]
        kinds = [self.classify(l) for l in lines]
        if kinds.count("small") > 10:
            self.names(b.doc[i], [l for l, k in zip(lines, kinds) if k == "small"])
            names = self.chapters[-1].pop()
            lines = [l for l, k in zip(lines, kinds) if k != "small"]
            kinds = [k for k in kinds if k != "small"]
        else:
            names = None
        x0s = Counter(round(l.x0) for l, k in zip(lines, kinds) if k == "body")
        left = min((x for x, n in x0s.items() if n == max(x0s.values())), default=0)
        ends = Counter(round(l.x1 / 3) * 3 for l, k in zip(lines, kinds) if k == "body")
        right = left + b.col
        if ends and ends.most_common(1)[0][1] >= (
                max(5, .35 * sum(ends.values())) if b.indent else 5):
            right = ends.most_common(1)[0][0]
            self.ragged = False
        else:
            self.ragged = bool(b.indent)
            widest = max((l.x1 for l, k in zip(lines, kinds) if k == "body"), default=right)
            if self.ragged and widest - left > b.col * .5:
                right = widest
        self.left = left
        pics = self.pictures(i) if b.kind[i] == "text" else []
        prev, k = None, 0
        while k < len(lines):
            l, kind = lines[k], kinds[k]
            while pics and pics[0][0] < l.y:
                self.picture(i, *pics.pop(0)[1:])
            if kind == "body" and self.verse(l, left, right):
                j = k + 1
                while (j < len(lines) and kinds[j] == "body" and self.verse(lines[j], left, right)
                       and lines[j].y - lines[j - 1].y < b.lead * 2.2):
                    j += 1
                last = self.chapters[-1][-1] if self.chapters and self.chapters[-1] else None
                if k == 0 and last and last["kind"] == "verse":      # suite de la page d'avant
                    last["lines"] += [runs_of(x, b.body) for x in lines[k:j]]
                    self.flow, prev, k = None, None, j
                    continue
                self.add("verse", lines=[runs_of(x, b.body) for x in lines[k:j]],
                         centred=j - k > 1 and all(self.centred(x) for x in lines[k:j]))
                self.flow, prev, k = None, None, j
                continue
            if kind == "bullet":
                runs = runs_of(l, b.body)
                while not re.sub(r"[•▪◦‣\s]", "", runs[0][0]):
                    runs.pop(0)
                runs[0][0] = re.sub(r"^[•▪◦‣\s]+", "", runs[0][0])
                self.flow = self.add("item", mark="•", runs=runs)
                self.flow["end"] = (l, right)
                prev = l
                k += 1
                continue
            if kind == "head":
                j = k + 1
                while (j < len(lines) and kinds[j] == "head"
                       and (lines[j].y - lines[j - 1].y < lines[j].size * 1.6
                            or start and k == 0 and (l.size >= b.body * 2 or
                                 lines[j].y - lines[j - 1].y < l.size * 2.1))
                       and (start and k == 0 and lines[j].size >= b.body * 2 or
                            start and k == 0 and l.size < b.body * 2
                            and self.centred(l) and self.centred(lines[j])
                            and lines[j].y - lines[j - 1].y < l.size * 2.2 or
                            abs(lines[j].size - l.size) < 1)
                       and not (l.size < b.body * 2
                                and lines[j].first["size"] < lines[j].size * .75)):
                    j += 1
                self.heading(lines[k:j], start and k == 0)
                k, prev = j, None
                continue
            if kind in ("quote", "small", "sign"):
                j = k + 1
                while j < len(lines) and kinds[j] == kind:
                    j += 1
                txt = [re.sub(r"\s+", " ", x.text.replace("\xad", "")).strip()
                       for x in lines[k:j]]
                last = self.chapters[-1][-1] if self.chapters and self.chapters[-1] else None
                if kind == "quote":
                    self.add("quote", text=" ".join(txt), cite="")
                elif kind == "small" and last and last["kind"] == "quote":
                    last["cite"] = " ".join(txt)
                else:
                    self.add("sign", lines=txt)
                k = j
                continue
            if kind == "ref":
                self.flow = self.add("ref", num=l.first["text"].strip(), runs=[])
                rest = [s for s in l.spans if s is not l.first]
                self.flow["runs"] = runs_of(Line(rest, (l.x0, l.y0, l.x1, l.y1), l.y, 0), b.body)
            elif kind == "item":
                rest = [s for s in l.spans if s is not l.first]
                self.flow = self.add("item", mark=l.first["text"].strip(), runs=runs_of(
                    Line(rest, (l.x0, l.y0, l.x1, l.y1), l.y, 0), b.body))
            elif self.flow and not self.breaks(prev, l, right):
                self.join(self.flow, l)
            else:
                self.flow = self.add("p", runs=runs_of(l, b.body),
                                     plain=bool(b.indent and l.x0 < left + b.indent * .6))
            self.flow["end"] = (l, right)
            prev = l
            k += 1
        for p in pics:
            self.picture(i, *p[1:])
        if names:
            self.chapters[-1].append(names)

    def picture(self, i, xref, rect):
        if xref not in self.seen:
            info = self.b.doc.extract_image(xref)
            data, ext = info["image"], info["ext"].replace("jpeg", "jpg")
            if ext not in ("jpg", "png") or info.get("colorspace", 3) > 3:
                data, ext = encode(self.b.render(i, rect), True)
            self.seen[xref] = f"img{len(self.images) + 1:03d}.{ext}"
            self.images.append((self.seen[xref], data))
        self.add("img", src=self.seen[xref], alt=self.b.alt.get(i + 1, ""), wide=False)

    def breaks(self, prev, l, right):
        """Cette ligne ouvre-t-elle un nouveau paragraphe ?"""
        b, f = self.b, self.flow
        last, last_right = f["end"]
        if f["kind"] == "ref":
            return False
        if is_bold(l.first) != is_bold(last.last):
            return True
        short = last.x1 < last_right - 6
        if self.ragged and short:                # le mot suivant aurait-il tenu sur la ligne ?
            word = len(l.text.split()[0]) + 1
            short = last.x1 + word * (last.x1 - last.x0) / len(last.text) < last_right
        if b.indent and f["kind"] == "p" and self.left + 6 < l.x0:
            return not (l.text.lstrip()[:1].islower() and ends_open(last.text))
        if prev is not None:
            if l.y - prev.y > b.lead * 1.5:
                return True
            return f["kind"] == "p" and short
        # changement de page : une ligne vide en tête signale un nouveau paragraphe
        if ends_open(last.text) and not short:
            return False
        return short or l.y > b.top + b.lead * .5

    # ---- parcours du livre

    def run(self):
        b = self.b
        starts = {e["page"] for e in b.toc if e["page"] < b.n} | set(b.marks)
        starts.discard(b.toc_page)
        i = 0
        while i < b.n:
            k = b.kind[i]
            if k in ("blank", "cover"):
                i += 1
                continue
            if i == b.toc_page:
                if b.kind[i - 1] != "art":
                    self.chapter()
                    first = b.pages[i][0]
                    if self.classify(first) == "head" and not re.search(r"\d", first.text):
                        self.heading([first], True)
                self.add("toc")
                i += 1
                continue
            if i - b.offset > 0 and (i in b.label or i > (b.toc_page or 0)):
                self.pending.append(i - b.offset)
            if i % 2 == 0 and self.quote_only(i) and i + 1 < b.n and self.quote_only(i + 1):
                # citation à cheval sur deux pages : on lit chaque ligne à travers la reliure
                self.pending.append(i + 1 - b.offset)
                both = [(l, p) for p in (0, 1) for l in b.pages[i + p]]
                rows = []
                for l, p in sorted(both, key=lambda x: x[0].y):
                    if rows and abs(rows[-1][0][0].y - l.y) < l.size * .5:
                        rows[-1].append((l, p))
                    else:
                        rows.append([(l, p)])
                txt = " ".join(l.text.strip() for r in rows for l, _ in sorted(r, key=lambda x: x[1]))
                self.add("quote", text=re.sub(r"\s+", " ", txt.replace("\xad", "")), cite="")
                i += 2
                continue
            if k == "art":
                spread = i % 2 == 0 and i + 1 < b.n and b.kind[i + 1] in ("art", "mixed")
                last = i + 1 if spread else i
                titled = any(self.classify(l) == "head" for l in b.pages[last])
                front = b.toc_page is not None and i < b.toc_page
                if front or titled and last + 1 in starts:
                    self.chapter()
                    if titled:
                        starts.discard(last + 1)
                        b.titled = last + 1
                photo = any(im[2] * im[3] > 5e5 for im in b.doc[i].get_images())
                im = b.art(i, last if spread else None)
                pages = [i, i + 1] if spread else [i]
                alt = next((b.alt[p + 1] for p in pages if p + 1 in b.alt), "")
                self.image(im, photo, alt, wide=spread)
                if spread and b.kind[last] == "mixed":
                    self.pending.append(last - b.offset)
                    self.text_page(last, False)
                i = last + 1
                continue
            start = i in starts or getattr(b, "titled", None) == i
            early = b.toc_page is not None and i < b.toc_page
            heads = [self.classify(l) == "head" for l in b.pages[i]]
            if i in starts:
                self.chapter()
                self.title_of[len(self.chapters) - 1] = b.marks.get(i)
                start = True
            elif early and heads and heads[0]:
                self.chapter()
                start = True
            if k == "mixed":
                self.image(b.art(i), False, b.alt.get(i + 1, ""))
            self.text_page(i, start)
            i += 1
        self.names_nav = [self.title_of.get(n) for n, c in enumerate(self.chapters) if c]
        self.chapters = [c for c in self.chapters if c]

    def quote_only(self, i):
        ls = self.b.pages[i]
        return self.b.kind[i] == "text" and all(self.classify(l) == "quote" for l in ls)

    def image(self, im, photo, alt, wide=False):
        data, ext = encode(im, photo)
        name = f"img{len(self.images) + 1:03d}.{ext}"
        self.images.append((name, data))
        self.add("img", src=name, alt=alt, wide=wide)


# ------------------------------------------------------- polices décoratives

def extract_fonts(book):
    """Récupère les polices TrueType décoratives et reconstruit leur table Unicode."""
    from fontTools.ttLib import TTFont, newTable
    from fontTools.ttLib.tables._c_m_a_p import CmapSubtable
    maps = defaultdict(lambda: defaultdict(Counter))
    names = {}
    for page in book.doc:
        here = defaultdict(list)
        for f in page.get_fonts():
            base = f[3].split("+")[-1]
            if f[1] == "ttf" and base != book.body_font:
                here[base].append(f[0])
        for tr in page.get_texttrace():
            xs = here.get(tr["font"].split("+")[-1])
            if xs and len(xs) == 1:
                names[xs[0]] = tr["font"].split("+")[-1]
                for ucs, gid, *_ in tr["chars"]:
                    if ucs >= 32 and gid > 0:
                        maps[xs[0]][ucs][gid] += 1
    best = {}
    for x, name in names.items():
        if name not in best or len(maps[x]) > len(maps[best[name]]):
            best[name] = x
    out = {}
    for name, x in best.items():
        try:
            font = TTFont(io.BytesIO(book.doc.extract_font(x)[3]))
            order = font.getGlyphOrder()
            cmap = {u: order[g.most_common(1)[0][0]] for u, g in maps[x].items()
                    if g.most_common(1)[0][0] < len(order)}
            sub = CmapSubtable.newSubtable(4)
            sub.platformID, sub.platEncID, sub.language, sub.cmap = 3, 1, 0, cmap
            font["cmap"] = t = newTable("cmap")
            t.tableVersion, t.tables = 0, [sub]
            nm = font["name"] = newTable("name")
            nm.names = []
            for nid, v in ((1, name), (2, "Regular"), (3, name), (4, name), (6, name)):
                nm.setName(v, nid, 3, 1, 0x409)
            post = font["post"] = newTable("post")
            post.formatType, post.italicAngle = 3.0, 0
            post.underlinePosition, post.underlineThickness, post.isFixedPitch = -100, 50, 0
            post.minMemType42 = post.maxMemType42 = post.minMemType1 = post.maxMemType1 = 0
            if "OS/2" not in font:
                add_os2(font, cmap)
            buf = io.BytesIO()
            font.save(buf)
            out[name] = buf.getvalue()
        except Exception as err:                      # police inexploitable : on s'en passe
            print(f"  police {name} ignorée ({err})", file=sys.stderr)
    return out


def add_os2(font, cmap):
    from fontTools.ttLib import newTable
    from fontTools.ttLib.tables.O_S_2f_2 import Panose
    o, hh, em = newTable("OS/2"), font["hhea"], font["head"].unitsPerEm
    for a in ("fsType usWeightClass usWidthClass ySubscriptXOffset ySuperscriptXOffset "
              "sFamilyClass ulUnicodeRange1 ulUnicodeRange2 ulUnicodeRange3 "
              "ulUnicodeRange4 ulCodePageRange1 ulCodePageRange2").split():
        setattr(o, a, 0)
    for a in ("ySubscriptXSize ySubscriptYSize ySubscriptYOffset ySuperscriptXSize "
              "ySuperscriptYSize ySuperscriptYOffset yStrikeoutPosition").split():
        setattr(o, a, em // 3)
    o.version, o.usWeightClass, o.usWidthClass = 3, 400, 5
    o.xAvgCharWidth, o.yStrikeoutSize, o.fsSelection = em // 2, em // 20, 64
    o.panose = Panose()
    for a in ("bFamilyType bSerifStyle bWeight bProportion bContrast bStrokeVariation "
              "bArmStyle bLetterForm bMidline bXHeight").split():
        setattr(o.panose, a, 0)
    o.achVendID = "PDF "
    o.usFirstCharIndex, o.usLastCharIndex = min(cmap), max(cmap)
    o.sTypoAscender = o.usWinAscent = max(hh.ascent, 0)
    o.sTypoDescender, o.usWinDescent = hh.descent, abs(hh.descent)
    o.sTypoLineGap = hh.lineGap
    o.sxHeight, o.sCapHeight = em // 2, em * 7 // 10
    o.usDefaultChar, o.usBreakChar, o.usMaxContext = 0, 32, 1
    font["OS/2"] = o


# ---------------------------------------------------------------- XHTML / EPUB

CSS = """@charset "utf-8";
body { margin: 0 4%%; line-height: 1.45; }
p { margin: 0 0 1em; text-align: justify; }
h1, h2, h3 { font-family: %(head)s; font-weight: %(weight)s; line-height: 1.2;
  text-align: left; page-break-after: avoid; break-after: avoid;
  -webkit-hyphens: none; hyphens: none; }
h1 { font-size: 2.1em; margin: 1.5em 0 1.6em; }
h1.chapitre { text-align: right; }
h1 .etiquette { display: block; font-size: .55em; text-align: center; margin-bottom: 1.8em; }
h1.centre, h2.centre, h3.centre { text-align: center; }
%(para)s
h1 .sous { font-size: .75em; }
p.vers { margin: 1em 0 1em 2em; text-indent: 0; text-align: left; }
p.vers.centre { margin-left: 0; text-align: center; }
h2 { font-size: 1.6em; margin: 1.6em 0 .7em; }
h3 { font-size: 1.2em; margin: 1.6em 0 .4em; }
h3 .etiquette { font-size: .7em; }
sup { font-size: .65em; line-height: 0; }
sup a { text-decoration: none; }
blockquote { font-family: %(quote)s; font-size: 1.7em; line-height: 1.35; margin: 1.4em 4%%;
  page-break-inside: avoid; break-inside: avoid; }
blockquote p { text-align: left; margin: 0; }
blockquote p.source { text-align: right; font-size: .6em; margin-top: .8em; }
.signature { font-family: %(head)s; font-size: 1.6em; line-height: 1.2; text-align: center;
  margin: 1em 0; -webkit-transform: rotate(-9deg); transform: rotate(-9deg); }
.signature .l2 { padding-left: 2em; }
ul.liste { list-style: none; margin: 0 0 1em; padding: 0; }
ul.liste li { margin: 0 0 .35em; padding-left: 1.5em; text-indent: -1.5em; }
.puce { display: inline-block; width: 1.5em; text-indent: 0; font-family: %(head)s; }
ul.noms { list-style: none; margin: 1em 0; padding: 0; font-family: %(quote)s;
  -webkit-column-count: 2; column-count: 2; }
ul.noms li { margin: 0 0 .3em; }
.ref { font-size: .9em; text-align: left; margin: 0 0 .5em; padding-left: 2.2em; text-indent: -2.2em; }
.ref .n { display: inline-block; width: 2.2em; text-indent: 0; font-weight: bold; }
.ref a { text-decoration: none; color: inherit; }
figure { margin: 1.5em 0; text-align: center; page-break-inside: avoid; break-inside: avoid; }
figure img { max-width: 100%%; max-height: 95vh; }
ol.sommaire, nav ol { list-style: none; padding: 0; margin: 0; }
ol.sommaire li { margin: 0 0 1em; padding-left: 1.8em; text-indent: -1.8em; }
ol.sommaire a { text-decoration: none; color: inherit; font-family: %(sans)s; }
ol.sommaire .n { display: inline-block; width: 1.8em; text-indent: 0; font-family: %(head)s; }
ol.sommaire .grand { font-family: %(head)s; font-size: 1.25em; }
nav ol ol { padding-left: 1.5em; }
.couverture { text-align: center; margin: 0; }
.couverture img { max-width: 100%%; max-height: 100vh; }
"""

URL = re.compile(r"(?:https?://|www\.)[\w./%~#?=-]*[\w/]")


def page_html(title, body, extra=""):
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            '<html xmlns="http://www.w3.org/1999/xhtml" '
            'xmlns:epub="http://www.idpf.org/2007/ops" '
            f'lang="{LANG}" xml:lang="{LANG}">\n<head><meta charset="utf-8"/><title>{esc(title)}</title>'
            f'<link rel="stylesheet" type="text/css" href="style.css"/></head>\n'
            f'<body{extra}>\n{body}\n</body>\n</html>\n')


LANG = "en"


class Writer:
    def __init__(self, builder, cfg, fonts):
        self.b, self.cfg, self.fonts = builder, cfg, fonts
        self.fix = cfg.get("remplacements", {})
        self.files = [f"ch{n:02d}.xhtml" for n in range(1, len(builder.chapters) + 1)]
        self.refs, self.marks, self.nav, self.called = {}, [], [], {}
        for f, c in zip(self.files, builder.chapters):
            for e in c:
                if e["kind"] == "ref":
                    self.refs[e["num"]] = f

    def t(self, s):
        for a, z in self.fix.items():
            s = s.replace(a, z)
        return s

    def mark(self, nums, f):
        out = ""
        for n in nums:
            self.marks.append((n, f))
            out += (f'<span epub:type="pagebreak" role="doc-pagebreak" id="page{n}" '
                    f'aria-label="{n}"></span>')
        return out

    def runs(self, runs, f):
        merged = []
        for r in runs:
            if r[0] is not None and merged and merged[-1][0] is not None \
                    and (merged[-1][1:] == r[1:] or not r[0].strip() and not merged[-1][3]
                         and merged[-1][4] is None):
                merged[-1][0] += r[0]
            else:
                merged.append(list(r))
        texts = [r for r in merged if r[0] is not None]
        if texts:
            texts[0][0], texts[-1][0] = texts[0][0].lstrip(), texts[-1][0].rstrip()
        out = ""
        for r in merged:
            if r[0] is None:
                out += self.mark(r[1], f)
                continue
            t, bold, ital, sup, goto = r
            t = self.t(re.sub(r" {2,}", " ", t))
            if not t:
                continue
            if sup:
                out += "<sup>" + re.sub(r"\d+", lambda m: self.call(m[0], f), t.strip()) + "</sup>"
                if t.endswith(" "):
                    out += " "
                continue
            a, core, z = re.match(r"(\s*)(.*?)(\s*)$", t, re.S).groups()
            h, pos = "", 0
            for m in URL.finditer(core):
                u = m[0] if m[0].startswith("http") else "https://" + m[0]
                h += esc(core[pos:m.start()], False) + f'<a href="{esc(u)}">{esc(m[0])}</a>'
                pos = m.end()
            h += esc(core[pos:], False)
            if goto is not None and core and not URL.search(core):
                h = f'<a href="@@P{goto - self.b.b.offset}@@">{h}</a>'
            if core and ital:
                h = f"<em>{h}</em>"
            if core and bold:
                h = f"<strong>{h}</strong>"
            out += a + h + z
        return out

    def call(self, n, f):
        if n not in self.refs:
            return n
        ident = ""
        if n not in self.called:
            self.called[n] = f
            ident = f' id="appel{n}"'
        return f'<a{ident} href="{self.refs[n]}#ref{n}">{n}</a>'

    def chapter(self, f, els):
        out, title, lst = [], None, False
        entry = dict(file=f, title=None, subs=[])
        fallback = self.b.names_nav[self.files.index(f)]
        for k, e in enumerate(els):
            kind = e["kind"]
            m = self.mark(e.get("marks", []), f)
            if lst and kind != "item":
                out.append("</ul>")
                lst = False
            if kind == "head":
                lines = [("".join(t for t, _ in l).strip(), l) for l in e["lines"]]
                lv = e["level"]
                ident = f"t{k}"
                if lv == 1:
                    small = [t for t, l in lines if l[0][1]]
                    big = [t for t, l in lines if not l[0][1]]
                    h = (f'<span class="etiquette">{esc(" ".join(small), False)}</span> ' if small else "")
                    if e["centred"] and len(big) == len(e["sizes"]):
                        h += "<br/>".join(
                            f'<span class="sous">{esc(t, False)}</span>' if z < .95 else esc(t, False)
                            for t, z in zip(big, e["sizes"]))
                    else:
                        h += "<br/>".join(esc(t, False) for t in big)
                    cls = ' class="chapitre"' if small else ' class="centre"' if e["centred"] else ""
                    if e["centred"] and len(big) > 2 and fallback:   # page de titre
                        big = [fallback]
                    out.append(f'<h1 id="{ident}"{cls}>{m}{h}</h1>')
                    entry["title"] = (" ".join(small) + " – " if small else "") + \
                        (" – " if e["centred"] else " ").join(big)
                else:
                    h = ""
                    for _, l in lines:
                        for t, sm in l:
                            t = esc(t, False)
                            h += f'<span class="etiquette">{t}</span>' if sm and t.strip() else t
                        h += " "
                    h = re.sub(r"\s+", " ", h).strip()
                    cls = ' class="centre"' if e["centred"] else ""
                    out.append(f'<h{lv} id="{ident}"{cls}>{m}{h}</h{lv}>')
                    if lv == 2:
                        entry["subs"].append((re.sub(r"\s+", " ", " ".join(t for t, _ in lines)), ident))
            elif kind == "p":
                cls = ' class="suite"' if e.get("plain") else ""
                out.append(f"<p{cls}>{m}{self.runs(e['runs'], f)}</p>")
            elif kind == "verse":
                cls = "vers centre" if e["centred"] else "vers"
                out.append(f'<p class="{cls}">{m}' +
                           "<br/>\n".join(self.runs(x, f) for x in e["lines"]) + "</p>")
            elif kind == "item":
                if not lst:
                    out.append('<ul class="liste">')
                    lst = True
                out.append(f'<li>{m}<span class="puce">{esc(e["mark"])}</span> '
                           f"{self.runs(e['runs'], f)}</li>")
            elif kind == "ref":
                n = e["num"]
                num = f'<a href="{self.called[n]}#appel{n}">{n}</a>' if n in self.called else n
                out.append(f'<p class="ref" id="ref{n}">{m}<span class="n">{num}</span>'
                           f"{self.runs(e['runs'], f)}</p>")
            elif kind == "quote":
                c = f'<p class="source">{esc(self.t(e["cite"]), False)}</p>' if e["cite"] else ""
                out.append(f'<blockquote>{m}<p>{esc(self.t(e["text"]), False)}</p>{c}</blockquote>')
            elif kind == "sign":
                ls = "<br/>".join(f'<span class="l{n}">{esc(t, False)}</span>'
                                  for n, t in enumerate(e["lines"], 1))
                out.append(f'<p class="signature">{m}{ls}</p>')
            elif kind == "names":
                li = "\n".join(f"<li>{'<s>' * s}{esc(t, False)}{'</s>' * s}</li>" for t, s in e["items"])
                out.append((f"<div>{m}</div>" if m else "") + f'<ul class="noms">\n{li}\n</ul>')
            elif kind == "img":
                out.append(f'<figure>{m}<img src="{e["src"]}" alt="{esc(e["alt"])}"/></figure>')
            elif kind == "toc":
                out.append((f"<div>{m}</div>" if m else "") + "@@TOC@@")
                entry["title"] = entry["title"] or (k and els[k - 1].get("alt")) or "Contents"
        if lst:
            out.append("</ul>")
        entry["title"] = entry["title"] or fallback
        if entry["title"]:
            self.nav.append(entry)
        return entry["title"], "\n".join(out)

    def printed_toc(self, start_file):
        li = []
        for e in self.b.b.toc:
            f = start_file.get(e["page"])
            if not f:
                continue
            h = f'<span class="n">{e["num"]}</span>{esc(e["small"], False)}'
            if e["big"]:
                h += f'<br/><span class="grand">{esc(e["big"], False)}</span>'
            li.append(f'<li><a href="{f}">{h}</a></li>')
        return '<ol class="sommaire">\n' + "\n".join(li) + "\n</ol>"

    def write(self, path):
        cfg, book = self.cfg, self.b.b
        title = cfg["titre"]
        docs = []
        for f, c in zip(self.files, self.b.chapters):
            t, body = self.chapter(f, c)
            docs.append((f, t or title, body))
        by_mark = dict(self.marks)
        start_file = {e["page"]: by_mark.get(e["page"] - book.offset) for e in book.toc}
        docs = [(f, t, b.replace("@@TOC@@", self.printed_toc(start_file))) for f, t, b in docs]

        def goto(m):
            n = int(m[1])
            return f'<a href="{by_mark[n]}#page{n}">{m[2]}</a>' if n in by_mark else m[2]

        docs = [(f, t, re.sub(r'<a href="@@P(-?\d+)@@">(.*?)</a>', goto, b)) for f, t, b in docs]

        cover = book.render(0)
        buf = io.BytesIO()
        cover.save(buf, "JPEG", quality=88)

        toc = "\n".join(
            f'<li><a href="{e["file"]}">{esc(e["title"], False)}</a>' +
            ("<ol>" + "".join(f'<li><a href="{e["file"]}#{i}">{esc(s, False)}</a></li>'
                              for s, i in e["subs"]) + "</ol>" if e["subs"] else "") + "</li>"
            for e in self.nav)
        pages = "\n".join(f'<li><a href="{f}#page{n}">{n}</a></li>' for n, f in sorted(self.marks))
        nav = f'<nav epub:type="toc" id="toc"><h1>{esc(title, False)}</h1><ol>\n{toc}\n</ol></nav>'
        if pages:
            nav += f'\n<nav epub:type="page-list" hidden="hidden"><ol>\n{pages}\n</ol></nav>'

        uid = "urn:isbn:" + cfg["isbn"] if cfg.get("isbn") else \
            "urn:uuid:" + str(uuid.uuid5(uuid.NAMESPACE_URL, title))
        n, pts = 0, ""
        for e in self.nav:
            n += 1
            pts += (f'<navPoint id="n{n}" playOrder="{n}"><navLabel><text>{esc(e["title"])}</text>'
                    f'</navLabel><content src="{e["file"]}"/>')
            for s, i in e["subs"]:
                n += 1
                pts += (f'<navPoint id="n{n}" playOrder="{n}"><navLabel><text>{esc(s)}</text>'
                        f'</navLabel><content src="{e["file"]}#{i}"/></navPoint>')
            pts += "</navPoint>\n"
        ncx = ('<?xml version="1.0" encoding="utf-8"?>\n<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" '
               f'version="2005-1"><head><meta name="dtb:uid" content="{uid}"/></head>'
               f'<docTitle><text>{esc(title)}</text></docTitle><navMap>\n{pts}</navMap></ncx>')

        quote = next((f for f in self.fonts if f in book.quote_fonts), None)
        hf = Counter(l.font for ls in book.pages for l in ls
                     if self.b.classify(l) == "head").most_common(1)
        hf = hf[0][0] if hf and hf[0][0] in self.fonts else None
        serif = bool(hf) and hf.split("-")[0] == book.body_font.split("-")[0]
        if serif:                 # titres dans la famille du texte : police de la liseuse
            hf = None
        sans = next((f for f in self.fonts if "roboto" in f.lower()), None)
        css = CSS % dict(head=f'"{hf}", sans-serif' if hf else "serif" if serif else "sans-serif",
                         weight="bold" if serif else "normal",
                         para="p { text-indent: 1.3em; margin: 0; }\np.suite, figure, blockquote p, "
                              ".ref, .signature { text-indent: 0; }\nul.liste { margin: 1em 0; }"
                              if book.indent else "",
                         quote=f'"{quote}", cursive' if quote else "cursive",
                         sans=f'"{sans}", sans-serif' if sans else "serif" if serif else "sans-serif")
        used = [f for f in (hf, quote, sans) if f]
        css = css.split("\n", 1)[0] + "\n" + "".join(
            f'@font-face {{ font-family: "{f}"; src: url("{f}.ttf"); }}\n' for f in used
        ) + css.split("\n", 1)[1]

        man = ['<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>',
               '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>',
               '<item id="css" href="style.css" media-type="text/css"/>',
               '<item id="cover-img" href="cover.jpg" media-type="image/jpeg" properties="cover-image"/>',
               '<item id="cover" href="cover.xhtml" media-type="application/xhtml+xml"/>']
        man += [f'<item id="{f[:-6]}" href="{f}" media-type="application/xhtml+xml"/>' for f in self.files]
        man += [f'<item id="{n_[:-4]}" href="{n_}" media-type="image/{"jpeg" if n_.endswith("jpg") else "png"}"/>'
                for n_, _ in self.b.images]
        man += [f'<item id="font-{f}" href="{f}.ttf" media-type="font/ttf"/>' for f in used]
        spine = '<itemref idref="cover"/>' + "".join(f'<itemref idref="{f[:-6]}"/>' for f in self.files)
        who = "".join(f"<dc:creator>{esc(a)}</dc:creator>" for a in cfg.get("auteurs", []))
        pub = f"<dc:publisher>{esc(cfg['editeur'])}</dc:publisher>" if cfg.get("editeur") else ""
        opf = ('<?xml version="1.0" encoding="utf-8"?>\n<package xmlns="http://www.idpf.org/2007/opf" '
               'version="3.0" unique-identifier="uid"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/">'
               f'<dc:identifier id="uid">{uid}</dc:identifier><dc:title>{esc(title)}</dc:title>'
               f'<dc:language>{LANG}</dc:language>{who}{pub}<meta property="dcterms:modified">'
               f'{datetime.now(timezone.utc):%Y-%m-%dT%H:%M:%SZ}</meta><meta name="cover" content="cover-img"/>'
               f'</metadata>\n<manifest>\n' + "\n".join(man) +
               f'\n</manifest>\n<spine toc="ncx">{spine}</spine></package>')

        with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
            z.writestr("mimetype", "application/epub+zip", zipfile.ZIP_STORED)
            z.writestr("META-INF/container.xml",
                       '<?xml version="1.0"?><container version="1.0" '
                       'xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile '
                       'full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/>'
                       "</rootfiles></container>")
            w = lambda name, data: z.writestr("OEBPS/" + name, data)
            w("content.opf", opf)
            w("toc.ncx", ncx)
            w("nav.xhtml", page_html(title, nav))
            w("style.css", css)
            w("cover.jpg", buf.getvalue())
            w("cover.xhtml", page_html(title, '<div class="couverture"><img src="cover.jpg" '
                                       f'alt="{esc(title)}"/></div>', ' epub:type="cover"'))
            for f, t, body in docs:
                w(f, page_html(t, body))
            for name, data in self.b.images:
                w(name, data)
            for f in used:
                w(f + ".ttf", self.fonts[f])


def main():
    global LANG
    ap = argparse.ArgumentParser(description="Convertit un PDF de type livre en EPUB 3.")
    ap.add_argument("pdf", type=Path)
    ap.add_argument("-o", "--sortie", type=Path)
    ap.add_argument("-c", "--config", type=Path, help="réglages JSON propres au livre")
    ap.add_argument("--titre")
    ap.add_argument("--auteur", action="append", help="répétable")
    ap.add_argument("--langue", help="code de langue du livre, ex. en, fr")
    ap.add_argument("--sans-polices", action="store_true", help="ne pas embarquer les polices du PDF")
    a = ap.parse_args()
    cfg = json.loads(a.config.read_text(encoding="utf-8")) if a.config else {}
    book = Book(a.pdf, cfg)
    meta = book.doc.metadata or {}
    cfg["titre"] = a.titre or cfg.get("titre") or meta.get("title") or a.pdf.stem
    if a.auteur:
        cfg["auteurs"] = a.auteur
    elif "auteurs" not in cfg and meta.get("author"):
        cfg["auteurs"] = [meta["author"]]
    LANG = a.langue or cfg.get("langue", "en")
    builder = Builder(book)
    builder.run()
    fonts = {} if a.sans_polices else extract_fonts(book)
    out = a.sortie or a.pdf.with_suffix(".epub")
    Writer(builder, cfg, fonts).write(out)
    print(f"{out} : {len(builder.chapters)} sections, {len(builder.images)} images, "
          f"{len(fonts)} polices ({book.n} pages lues)")


if __name__ == "__main__":
    main()
