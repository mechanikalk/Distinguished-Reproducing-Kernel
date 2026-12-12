"""Cross-check the transfer ledger from the local Lean sources using Python only."""
import argparse
import ast
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DEST = HERE / "ledger.json"
N = 18
FACTS = set(range(N))
BASIS = [0, 1, 2, 3, 4, 5, 6, 7, 17]
ROUTE = [8, 9, 10, 11, 12, 13, 14, 16, 15]
PREMISES = [[15]] * 8 + [
    [1, 2, 3, 4, 5, 6, 17], [1, 2, 3, 4, 5, 8, 17], [1, 2, 3, 4, 5, 8, 17],
    [1, 2, 3, 4, 5, 7, 8, 9, 10, 17], [1, 9, 10, 11, 17], [12],
    [0, 1, 9, 10, 11, 13, 17], [16], [14], [15],
]
TERMS = [
    "¬ Box Q", "GridTests Q e f", "Transversal Q e f", "Rise Q e f", "Shear Q e f",
    "Reflection Q e f i", "Projection Q e f", "SparseTests Q e f i", "Rays Q e f",
    "LeanDrawings Q e f i", "UnitSteps Q e f", "ClusterTests Q e f i", "IntegerSteps Q e f",
    "CodeAgreement Q e f", "PointGround Q e f i", "MarkedChart Q e f i",
    "Journal.Live Q e f i", "RadialSymmetry Q e",
]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def block(text, label):
    """Read a complete declaration in this source layout. Reject ambiguous matches."""
    starts = list(re.finditer(r"(?m)^" + re.escape(label) + r"(?=\s|$)", text))
    require(len(starts) == 1, f"Missing or repeated {label}")
    tail = text[starts[0].end():]
    stop = re.search(r"(?m)^(?:def|theorem|structure|abbrev|private|namespace|end|#print)\s", tail)
    require(stop is not None, label)
    return " ".join(tail[:stop.start()].split())


def numbers(text):
    # These Lean lists contain only decimal numerals, brackets, commas and tuple syntax.
    require(re.fullmatch(r"[\[\](),0-9 ]+", text), text)
    return ast.literal_eval(text)


def parse(sources):
    # The four files use non-nested comments and no string or character constants.
    def clean(key):
        src = sources[key].decode("utf-8")
        src = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", src, flags=re.S)
        require("/-" not in src and "-/" not in src and '"' not in src, key)
        return re.sub(r"--[^\n]*", "", src)

    ledger, meaning, coupling, joint = map(clean, ("Ledger", "Meaning", "Coupling", "Joint"))
    table = numbers(block(ledger, "def rules : Table :="))
    basis = numbers(block(ledger, "def basis :="))
    require(table == [(pre, i) for i, pre in enumerate(PREMISES)], "Unexpected table")
    require(basis == BASIS, "Unexpected input addresses")
    for ps, head in table:
        require(ps and len(ps) == len(set(ps)) and set(ps) <= FACTS and head not in ps,
                f"Invalid rule {head}")
    # Removing the chart as a target leaves a descending order on all premises.
    # From an actual chart the rules can reconstruct all addresses. Conversely
    # the dependency chain back to the chart concerns exact support only.
    order = [15, 17, *range(15), 16]
    require(all(head == 15 or all(order.index(p) < order.index(head) for p in ps)
                for ps, head in table), "Descending ranks")
    require(saturate(table, [15])[0] == FACTS, "Chart closure")
    cases = block(meaning, "def meaning (Q : X → X → Prop) (e f i : X) : Interpretation")
    entries = cases.split("|")
    require(entries[0] == "" and entries[-1].strip() == "_ => False", "Default or prefix")
    terms = []
    for n, entry in enumerate(entries[1:-1]):
        tag, expr = entry.split("=>")
        require(tag.strip() == str(n), f"Unexpected address {tag}")
        terms.append(expr.strip())
    require(terms == TERMS, "Address meanings")
    for label, expected in [
        ("def Equation (V : Interpretation) :=", "∀ n, V n ↔ ∃ r ∈ rules, r.2=n ∧ Holds V r.1"),
        ("def allFacts :=", "List.range 18"),
        ("abbrev Task :=", "Option (Fin 18)"),
        ("def omitOne (a : Fin 18) :=", "allFacts.filter (fun n => decide (n≠a.val))"),
        ("def start : Task → List Nat", "| none => basis | some a => omitOne a"),
        ("def query (t : Task) : Question :=", "(start t,allFacts)"),
        ("def answer (t : Task) : Proof :=", "(saturate rules (start t)).2"),
        ("theorem build :", "complete rules (query none) (answer none)=true ∧ "
         "answer none=[8,9,10,11,12,13,14,16,15] := by decide"),
        ("theorem restores :", "∀ a : Fin 18, complete rules (query (some a)) "
         "(answer (some a))=true ∧ answer (some a)=[a.val] := by decide"),
    ]:
        require(block(ledger, label) == expected, label)
    link = block(coupling, "structure Linked (C : Nat → Type) (U V : Interpretation) : Prop where")
    require(link == "live : V 16 ↔ Journal.Equation U ∧ ∃ n, U n "
                    "dimension : U 29 ↔ ∀ m, C m → m=2 reverse : ∀ m, C m → V 17", "Link")
    require(block(joint, "def Joint (Q : X → X → Prop) (e f i : X) :=") ==
            "Journal.Equation (Journal.meaning Q e f i) ∧ Equation (meaning Q e f i)", "Joint")
    return table, basis, terms


def saturate(table, start):
    known, trace = set(start), []
    while True:
        for index, (ps, head) in enumerate(table):
            if head not in known and set(ps) <= known:
                known.add(head)
                trace.append(index)
                break
        else:
            return known, trace


def accepts(table, start, trace):
    known = set(start)
    for index in trace:
        if not 0 <= index < len(table):
            return False
        ps, head = table[index]
        if not all(p in known for p in ps):
            return False
        known.add(head)
    return known == FACTS


def derivations(table, basis):
    traces = []
    tasks = [("basis", basis, ROUTE)] + [
        (f"omit {n}", sorted(FACTS - {n}), [n]) for n in range(N)]
    for label, start, expected in tasks:
        reached, proof = saturate(table, start)
        require(reached == FACTS and proof == expected, label)
        require(accepts(table, start, proof) and not accepts(table, start, proof[:-1]), label)
        repairs = [i for i in range(N) if accepts(table, start, [i])]
        require(repairs == ([] if start == basis else proof), label)
        traces.append(dict(task=label, input=start, proof=proof))
    subsets = 0
    for k in range(len(basis) + 1):
        for xs in combinations(basis, k):
            reached, _ = saturate(table, xs)
            require((15 in reached) == (reached == FACTS) == (k == len(basis)), xs)
            subsets += 1
    require(subsets == 512 and saturate(table, []) == (set(), []), "Basis enumeration")
    return traces, subsets


def fixed_points(table):
    masks = [(sum(1 << p for p in ps), 1 << head) for ps, head in table]
    full = (1 << N) - 1
    fixed = []
    for bits in range(full + 1):
        supported = sum(output for needed, output in masks if bits & needed == needed)
        if bits == supported:
            fixed.append(bits)
    require(fixed == [0, full], "Unexpected fixed valuations")
    return fixed


def linked_cases(fixed):
    # Condition on the earlier theorem that the 35-address Boolean solutions are
    # empty and full. A family is summarized by existence and a counterexample.
    cases = []
    for old, bits, some, wrong in product((False, True), fixed, (False, True), (False, True)):
        if wrong and not some:
            continue
        if (bool(bits & (1 << 16)) == old and old == (not wrong)
                and (not some or bits & (1 << 17))):
            cases.append(dict(old_full=old, new_full=bits == (1 << N) - 1,
                              has_candidate=some, has_wrong_dimension=wrong))
    require(len(cases) == 2 and {x["has_candidate"] for x in cases} == {False, True}
            and all(x["old_full"] and x["new_full"] and not x["has_wrong_dimension"]
                    for x in cases), "Conditional link")
    return cases


def inventory():
    src = {k: (HERE / f"NativeStep{k}.lean").read_bytes()
           for k in ("Ledger", "Meaning", "Coupling", "Joint")}
    table, basis, terms = parse(src)
    traces, subsets = derivations(table, basis)
    fixed = fixed_points(table)
    return {
        "source_sha256": {f"NativeStep{k}.lean": sha256(v).hexdigest() for k, v in src.items()},
        "claims": [dict(id=i, statement=s) for i, s in enumerate(terms)],
        "outside": "False",
        "rules": [dict(index=i, premises=p, head=h) for i, (p, h) in enumerate(table)],
        "basis": basis, "target": sorted(FACTS), "certificates": traces,
        "basis_subsets": subsets, "boolean_valuations": 1 << N, "fixed_masks": fixed,
        "linked_cases": linked_cases(fixed),
        "scope": [
            "Proof entries are zero-based rule indices. The nine seeds are minimal for forward recovery of address 15 within this table.",
            "Each bit represents one transfer address. The isolated exact-support equation admits the empty and full Boolean valuations.",
            "The link calculation assumes the earlier journal's Boolean fixed-point classification and both exact equations. The live link uses transfer 16, dimension uses journal 29, and shared reversal uses transfer 17.",
            "The abstract linked pair is full even for an empty candidate family. In the geometric interpretation journal 19 gives existence and journal 29 restricts every realization to dimension two.",
            "Lean checks the implications, interpretations and general propositional results separately. This enumeration covers finite Boolean valuations only. It does not prove uniqueness of the underlying geometry."
        ]
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--create", action="store_true", help="write a new inventory")
    args = parser.parse_args()
    data = inventory()
    expected = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    if args.create:
        with DEST.open("x", encoding="utf-8") as out:
            out.write(expected)
    require(DEST.read_text(encoding="utf-8") == expected, "ledger.json differs from the inventory")
    print("PASS  18 meanings and rules, 9 forward steps and 18 individual repairs")
    print("PASS  512 subsets, 262144 Boolean valuations and 2 conditional link cases")


if __name__ == "__main__":
    main()
