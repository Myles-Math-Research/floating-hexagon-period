"""Inspect internal citations, equation links, and external references of this preprint."""
from pathlib import Path
import re
import sys
from pypdf import PdfReader


def check(file):
    pdf = PdfReader(file)
    tex = Path(__file__).with_name("paper.tex").read_text(encoding="utf-8")
    expected = set(re.findall(r'\\href\{(https://[^}]+)\}', tex))
    bibliography = set(re.findall(r'^\\bibitem\[.*?\]\{(.*?)\}', tex, re.M))
    dests, uris = [], []
    for page in pdf.pages:
        for ref in page.get("/Annots", []):
            annot = ref.get_object()
            if annot["/Subtype"] != "/Link":
                continue
            action = annot["/A"]
            if action["/S"] == "/URI":
                uris.append(str(action["/URI"]))
            elif action["/S"] == "/GoTo":
                name = action["/D"]
                target = pdf.named_destinations.get(name)
                if not target or pdf.get_destination_page_number(target) < 0:
                    raise ValueError(f"Broken destination {name}")
                dests.append(str(name))
            else:
                raise ValueError("Unexpected link action")
    if set(uris) != expected or not uris:
        raise ValueError(f"URL mismatch {expected ^ set(uris)}")
    if {"cite." + k for k in bibliography} - set(dests) or not bibliography:
        raise ValueError("Missing citation links")
    print(f"{len(dests)} internal links checked, all {len(bibliography)} references cited")
    print(f"{len(uris)} external links, {len(expected)} distinct URLs agree with the source")
    print("This check does not contact the remote sites.")


if __name__ == "__main__":
    check(sys.argv[1])

