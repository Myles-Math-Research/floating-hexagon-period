# Rebuild the preprint

The [TeX source](paper.tex) uses the unmodified official [JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with its preprint option. This independent work has not been peer reviewed. The layout does not imply submission or endorsement.

## In a disposable copy of the package

From `manuscript/`, obtain [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) and save it beside `paper.tex` without changing line endings. The build checks its SHA-256 against `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. The style is an external input, omitted from this distribution. Preserve its upstream notices. See [STYLE-LICENSE](STYLE-LICENSE) for the two layout helpers.

Use Python 3.11 or later with Tectonic on PATH. For the optional PDF checks use an isolated Python environment with the packages in [requirements.txt](requirements.txt). The following commands are for a POSIX shell.

~~~sh
python3 -m pip install -r requirements.txt
export SOURCE_DATE_EPOCH=1798675200
python3 -B build.py paper.tex --output ../rebuilt.pdf
python3 -B check_pdf.py ../rebuilt.pdf
python3 -B check_links.py ../rebuilt.pdf
~~~

The supplied [figure](gaps.pdf) suffices. To redraw it in the disposable copy, run `python3 -B draw.py` before the build. The figure was generated with Matplotlib 3.10.6 and NumPy 2.3.2. Its curves use the two exact branches in Section 2. It contains no imported images.

The reference paper used Tectonic 0.17.0+20260731. Tectonic may fetch missing TeX components on first use. With an already populated cache add `--cached` to the build command to work offline. A clean temporary directory holds TeX intermediates. Use `--output ../paper.pdf` only when intentionally replacing the distributed PDF in a copy. Binary output may depend on fonts, platform and TeX resources.

The PDF checks cover title and author metadata, page dimensions, margins, direct font resources, folios, internal destinations and correspondence between external URLs and the source. They do not assess the mathematics or contact the cited sites. Inspect the rendered pages as well, especially the figure, equations, table, citations and proof endings. The reference PDF has 14 pages. [Return to verification](../VERIFICATION.md).
