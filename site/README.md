# Research site

The [public catalogue](https://muhammadsqlan.github.io/math-with-ai/) is generated from [catalog.json](../catalog.json), the individual result pages and their mathematical notes. The HTML includes every result and uses native MathML for typeset mathematics. Search, subject and Lean filters can be combined and shared by URL.

## Build

Use Python 3.10 or later, Git and Pandoc 3. From the repository root, choose a new output directory.

    python3 -B scripts/build_site.py --output preview/math-with-ai
    python3 -B scripts/check_site.py preview/math-with-ai
    python3 -m http.server --directory preview

The preview is served under the same project path as GitHub Pages. After editing the research catalogue, regenerate its GitHub tables into a new directory and compare the changes before copying them back.

    python3 -B scripts/catalogue.py --output updated-indexes

## Design credits

The layout, stylesheet and filtering behavior are adapted from Cinna Davis’s [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/3dea54fb7c73a22ef50892cfe9905f10eac717c4/site). The [upstream MIT license](LICENSE) applies to these design components. The mathematical entries retain their individual source and literature credits.

The reading palette follows the [published reference catalogue](https://itsdavis.com/solved-conjectures/). The self-hosted typefaces are distributed under their respective SIL Open Font Licenses. [Newsreader](assets/fonts/NEWSREADER-OFL.txt) · [Geist](assets/fonts/GEIST-OFL.txt)
