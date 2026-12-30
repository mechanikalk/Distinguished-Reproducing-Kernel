"""Review restrictions in actual statement bodies, apart from proof use."""
import json
import re

from check_line_positions import NS, ROOT, SAVED, points, require, sha
from review_sign_fraction import index, measurements, meetings

def bodies(names, theorems=False):
    """Definition types omit the conjunctions. Read the hash-checked sources."""
    sources = json.loads((SAVED / "summary.json").read_text())["sources"]
    found = {}
    pattern = re.compile(r"^def (\w+) .*?(?=\n\S|\Z)", re.M | re.S)
    if theorems:
        pattern = re.compile(r"^theorem (\w+)\b.*?(?= :=)", re.M | re.S)
    for filename, digest in sources.items():
        if not filename.startswith("bsd-"):
            continue
        raw = (ROOT / filename).read_bytes()
        require(sha(raw) == digest, "Changed definition source " + filename)
        text = raw.decode()
        for match in pattern.finditer(text):
            name = match[1]
            if name not in names:
                continue
            require(name not in found, "Ambiguous definition " + name)
            line = text.count("\n", 0, match.start()) + 1
            found[name] = f"{filename}#L{line}\n{match[0].strip()}"
    require(found.keys() == names, "Missing definition " + str(names - found.keys()))
    return found


def frontier(scopes, left, right):
    both = {n for n, s in scopes.items() if {left, right} <= s}
    return {n for n in both if not (scopes[n] - {n}) & both}


def inspect():
    rows = index(SAVED)
    scopes = {n[len(NS):]: measurements(rows, n) for n in rows if n.startswith(NS)}
    direct = {n for n in scopes if NS+"BUBSD" in rows[NS+n][
        3 if rows[NS+n][1] == "definition" else 4]}
    print("Direct mentions of BUBSD in statements and definitions", len(direct), *sorted(direct))
    selected = direct | {"BUBSD", "BUClaim", "BUIndependent", "BUAdvance", "BUFree", "BOThin",
                         "BOFades", "BUChain", "BULine", "BZkRead", "BZkMark", "bzk_rank",
                         "BSqAt", "BSqFace", "BSqCheck", "bsq_exact", "bsq_reverse", "bzk_mark",
                         "bcl_both", "bfr_grid", "bfr_fraction", "BPySteps", "bpy_chain"}
    selected.update(n for n in scopes if re.match(r"^(BLo[A-Z]|blo_)", n))
    for pair, front in meetings(scopes):
        print(*pair, "innermost occurrences", len(front), *sorted(front))
        selected.update(front)
    for left in ("BLoLine", "BLoBalance", "BUFree"):
        for right in ("BSqFace", "BOFades", "BUChain", "BSqAt", "BUCount"):
            front = frontier(scopes, left, right)
            print(left, right, "innermost occurrences", len(front), *sorted(front))
            selected.update(front)
    definitions = {n for n in selected if rows[NS+n][1] == "definition"}
    for group, theorem in ((definitions, False), (selected-definitions, True)):
        for name, source in sorted(bodies(group, theorems=theorem).items()):
            print("\n", name, source)
    print("\nStatement dependencies and proof dependencies")
    terms = {"BUIndependent", "BOThin", "BOFades", "BUBSD", "BUChain", "BPySteps", "BUFree",
             "BORepeat", "BUCoeff", "BUCount", "BULine", "BSqAt", "BSqFace", "BLoBalance",
             "BLoLine", "BLoChain", "BSqCheck", "BUPoint"}
    for name in sorted(n for n in scopes if re.match(r"^(BLo[A-Z]|blo_)", n)):
        print(name, "type", *sorted(terms & scopes[name]))
        deps = points.lock.closure(rows, NS + name)
        print(name, "proof closure", *sorted(t for t in terms if NS+t in deps))


if __name__ == "__main__":
    inspect()
