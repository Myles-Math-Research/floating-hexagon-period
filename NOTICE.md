# Reuse and third-party notices

The following grants cover original material to the extent that contributors hold the relevant rights. Existing upstream rights and notices remain in effect.

## Code

The [MIT license](LICENSE) covers the original Lean files in `formal/`, the scripts and test input in `checks/`, and `manuscript/draw.py` and `manuscript/check_links.py`. Keep the copyright and permission notices with copies and substantial portions.

The preprint tooling in [build.py](manuscript/build.py) and [check_pdf.py](manuscript/check_pdf.py) is distributed under its own [MIT notice](manuscript/STYLE-LICENSE). The source started from the corresponding blank layout. The official JMLR style remains external. See [build instructions](manuscript/BUILD.md) for the pinned source and digest.

## Paper and documentation

Original paper text in [paper.pdf](paper.pdf) and [paper.tex](manuscript/paper.tex), the original [figure](manuscript/gaps.pdf), the two READMEs and the original explanatory material are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Give appropriate credit, link to the license and indicate changes. A suggested credit is *Period and Edge Turn of the Floating Hexagon*, [v1.0.0](https://github.com/Myles-Math-Research/floating-hexagon-period/tree/v1.0.0), CC BY 4.0.

## External material

- The [AKZ preprint](https://arxiv.org/abs/2604.10330v1) is the source of the question and equations. Literature and mathematical antecedents are cited in the paper. Third-party publications, their wording and any associated rights are outside the grants above.
- The PDF files include embedded font subsets from the typesetting and plotting tools. The fonts retain their terms. See [Latin Modern](https://ctan.org/pkg/lm), [AMSFonts](https://ctan.org/pkg/amsfonts) and [Matplotlib's distributed software notices](https://matplotlib.org/stable/project/license.html).
- Lean, Mathlib, their dependencies, Tectonic and Python packages retain their upstream licenses. No precompiled library, style file, font distribution or external dataset is bundled. The numerical checks generate their inputs from the displayed equations. Files in `evidence/` are run transcripts, with tool output and version identifiers included for reproducibility.
