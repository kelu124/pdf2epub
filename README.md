# pdf2epub

Convert book-style PDFs into clean, reflowable EPUB 3 files, keeping as much of the original layout as possible.

It is a single Python script. It works from the text and geometry already in the PDF: no OCR, no AI models, no GPU.

## Install

```bash
git clone https://github.com/kelu124/pdf2epub.git
cd pdf2epub
pip install -r requirements.txt
```

## Usage

```bash
python pdf2epub.py book.pdf
python pdf2epub.py book.pdf -o book.epub -c settings.json
```

| Option | Purpose |
|---|---|
| `-o`, `--sortie` | Output file (default: the PDF's name with `.epub`) |
| `-c`, `--config` | JSON settings for this book (see below) |
| `--titre` | Title (default: from the settings, then the PDF metadata) |
| `--auteur` | Author; repeat it for several authors |
| `--langue` | Language code of the book, e.g. `en` or `fr` (default: `en`) |
| `--sans-polices` | Do not embed the PDF's decorative fonts |

The option names, messages and code comments are in French.

## What it does

- **Text:** rejoins paragraphs split across lines and pages, and removes end-of-line hyphenation.
- **Page furniture:** removes running headers and page numbers. Page numbers are kept as EPUB page markers.
- **Structure:** splits the book into chapters and builds a clickable table of contents, from the PDF bookmarks or, failing that, from the printed contents page.
- **Styling:** keeps bold, italics, superscripts, strikethrough, headings, lists, verse, pull quotes and decorative fonts.
- **Links:** links reference numbers to a numbered bibliography, and index entries to their pages.
- **Images:** keeps images, and turns drawn pages into pictures. Drawings that span two facing pages are joined.

## Settings file

Optional. It holds what the script cannot work out by itself. Every key is optional.

| Key | Meaning |
|---|---|
| `titre`, `auteurs`, `langue`, `editeur`, `isbn` | Metadata (`auteurs` is a list) |
| `polices_citation` | Fonts used for pull quotes, e.g. `["Mumsies"]` |
| `pivoter` | PDF page numbers of drawn pages printed upside down, e.g. `[144]` |
| `alt` | Alternative text for images, by PDF page number, e.g. `{"9": "Contents"}` |
| `mots_composes` | Compound words whose hyphen falls at a line end, e.g. `["well-oiled"]` |
| `remplacements` | Text corrections, e.g. `{"m ake": "make"}` |

Page numbers here are positions in the PDF, starting at 1, not the numbers printed on the pages.

Example:

```json
{
  "titre": "My Book",
  "auteurs": ["Jane Doe"],
  "langue": "en",
  "mots_composes": ["well-oiled", "common-sense"]
}
```

## Tested on

| Book | PDF pages | Settings |
|---|---|---|
| *Corporate Rebels* (Minnaar, de Morree) | 225 | `reglages_corporate_rebels.json` |
| *Heretics* (Chesterton, CCEL edition) | 125 | `reglages_heretics.json` |
| *Orthodoxy* (Chesterton, CCEL edition) | 119 | `reglages_orthodoxy.json` |

All three outputs pass [EpubCheck](https://www.w3.org/publishing/epubcheck/) without errors. The books themselves are not included.

## Limitations

- Scanned PDFs need OCR first: the text must be selectable.
- Only single-column books are supported.
- Footnotes at the bottom of the page are not handled; they stay in the running text.
- Tables and equations are not handled.
- A PDF does not say whether a line-end hyphen belongs to the word. The script guesses from the rest of the book, so check the result and use `mots_composes` for the exceptions.
