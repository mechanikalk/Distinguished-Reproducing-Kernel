"""Cross-check the local incidence ledger from the Lean sources using Python only."""
import argparse
import ast
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DEST = HERE / "ledger.json"
N = 17
FACTS = set(range(N))
BASIS = list(range(8))
ROUTE = list(range(8, 17))
PREMISES = [[16]] * 8 + [
    [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 8], [1, 2, 3, 4, 5, 8],
    [1, 2, 3, 4, 5, 7, 9, 10], [1, 9, 10, 11], [1, 9, 11, 12],
    BASIS, [1, 2, 3, 4, 5], [1, 9, 10, 13, 14]
]
TERMS = [
    "RowSeparation Q", "LeanPencils Q e f", "Transversal Q e f", "Rise Q e f",
    "Shear Q e f", "Reflection Q e f i", "Projection Q e f", "SparseTests Q e f i",
    "Rays Q e f", "LeanDrawings Q e f i", "UnitSteps Q e f", "ClusterTests Q e f i",
    "IntegerSteps Q e f", "PointTests Q e f i", "¬ Box Q", "Fork Q", "PointGround Q e f i",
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
    # The three files use non-nested comments and no string or character constants.
    def clean(key):
        src = sources[key].decode("utf-8")
        src = re.sub(r"/-(?:(?!/-|-/).)*-/", " ", src, flags=re.S)
        require("/-" not in src and "-/" not in src and '"' not in src, key)
        return re.sub(r"--[^\n]*", "", src)

    ledger, queries, meaning = map(clean, ("Table", "Queries", "Meaning"))
    table = numbers(block(ledger, "def rules : Table :="))
    basis = numbers(block(queries, "def basis :="))
    require(table == [(pre, i) for i, pre in enumerate(PREMISES)], "Unexpected table")
    require(basis == BASIS, "Unexpected input addresses")
    for ps, head in table:
        require(ps and len(ps) == len(set(ps)) and head not in ps and
                all(p == 16 or 0 <= p < head for p in ps), f"Invalid rule {head}")
    require(saturate(table, [16])[0] == FACTS, "Ground closure")
    require(block(ledger, "def Equation (V : Interpretation) :=") ==
            "∀ n, V n ↔ ∃ r ∈ rules, r.2=n ∧ Holds V r.1", "Equation")
    cases = block(meaning, "def meaning (Q : X → X → Prop) (e f i : X) : Interpretation")
    entries = cases.split("|")
    require(entries[0] == "" and entries[-1].strip() == "_ => False", "Default or prefix")
    terms = []
    for n, entry in enumerate(entries[1:-1]):
        tag, expr = entry.split("=>")
        require(tag.strip() == str(n), f"Unexpected address {tag}")
        terms.append(expr.strip())
    require(terms == TERMS, "Address meanings")
    require(block(meaning, "def Repairs (Q : X → X → Prop) (e f i : X) :=") ==
            "LocalCheck.Single rules (meaning Q e f i)", "Repair predicate")
    for label, expected in [
        ("def allFacts :=", "List.range 17"),
        ("abbrev Task :=", "Option (Fin 17)"),
        ("def omitOne (a : Fin 17) :=", "allFacts.filter (fun n => decide (n≠a.val))"),
        ("def start : Task → List Nat", "| none => basis | some a => omitOne a"),
        ("def query (t : Task) : Question :=", "(start t,allFacts)"),
        ("def answer (t : Task) : Proof :=", "(saturate rules (start t)).2"),
        ("theorem build :", "complete rules (query none) (answer none)=true ∧ "
         "answer none=[8,9,10,11,12,13,14,15,16] := by decide"),
        ("theorem restores :", "∀ a : Fin 17, complete rules (query (some a)) "
         "(answer (some a))=true ∧ answer (some a)=[a.val] := by decide"),
    ]:
        require(block(queries, label) == expected, label)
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
            require((16 in reached) == (reached == FACTS) == (k == len(basis)), xs)
            subsets += 1
    require(subsets == 256 and saturate(table, []) == (set(), []), "Basis enumeration")
    return traces, subsets


def valuations(table):
    # The one-step operator F returns the heads whose premises all hold.
    # A model has F(V) ⊆ V. Direct support has V ⊆ F(V).
    masks = [(sum(1 << p for p in ps), 1 << head) for ps, head in table]
    full, ground = (1 << N) - 1, 1 << 16
    closure = [0] * (full + 1)
    fixed, supported, minimal = [], [], []
    models = deletable = 0
    # Every strict enlargement is larger as a mask. Thus the forward
    # closure of V ∪ F(V) has already been computed whenever it is needed.
    for bits in range(full, -1, -1):
        image = sum(head for ps, head in masks if bits & ps == ps)
        expanded = bits | image
        closed = expanded == bits
        models += closed
        closure[bits] = bits if closed else closure[expanded]
        if image == bits:
            fixed.append(bits)
        if bits & image == bits:
            supported.append(bits)

    for bits, reached in enumerate(closure):
        # With a monotone checker, deleting a fact and starting from
        # everything else is the strongest permitted initial context.
        smaller = [closure[bits ^ h] for _, h in masks if bits & h]
        delete = all(rebuilt == reached for rebuilt in smaller)
        deletable += delete
        require(delete == (bits == 0 or
                           (bool(bits & ground) and closure[bits ^ ground] == full)),
                f"Unexpected deletion recovery at {bits}")
        require((delete and reached == bits) == (bits in fixed), f"Model recovery at {bits}")
        if reached == full and full not in smaller:
            minimal.append(sorted(i for i in FACTS if bits & (1 << i)))
    require(fixed == [full, 0] and supported == [full, full ^ (1 << 15), 0], "Support")
    require(models == 58440 and deletable == 3737, "Valuation totals")
    require(len(minimal) == 11 and BASIS in minimal and [16] in minimal, "Generating sets")
    # Boolean shadows of force_separation and PencilMoves.fork. Starting
    # with support, apply only these two constraints, not every forward rule.
    moves, fork = masks[15]
    separated = 1
    force = [v for v in supported if v & (separated | fork)]
    draw = [v for v in supported if v & moves != moves or v & fork]
    joint = sorted(set(force) & set(draw))
    require(len(force) == len(draw) == 2 and joint == [full], "Joint constraints")
    return dict(boolean_valuations=full + 1, models=models, deletion_valuations=deletable,
                supported_masks=sorted(supported), fixed_masks=sorted(fixed),
                supported_with_separation_constraint=sorted(force),
                supported_with_fork_rule=sorted(draw), supported_with_both=joint,
                minimal_generating_sets=minimal)


def inventory():
    src = {k: (HERE / f"NativeLocal{k}.lean").read_bytes() for k in ("Table", "Queries", "Meaning")}
    table, basis, terms = parse(src)
    traces, subsets = derivations(table, basis)
    return {
        "source_sha256": {f"NativeLocal{k}.lean": sha256(v).hexdigest() for k, v in src.items()},
        "claims": [dict(id=i, statement=s) for i, s in enumerate(terms)],
        "outside": "False",
        "rules": [dict(index=i, premises=p, head=h) for i, (p, h) in enumerate(table)],
        "basis": basis, "target": sorted(FACTS), "certificates": traces,
        "basis_subsets": subsets, **valuations(table),
        "scope": [
            "A proof lists zero-based rule indices. Among subsets of the eight tests, only the full set derives address 16. The enumeration also allows arbitrary addresses as starting facts.",
            "A mask has bit i set when address i holds. Models are closed under the rules. Supported valuations supply a directly enabled rule for every true fact. Fixed valuations satisfy both conditions.",
            "Without closure, direct support also permits the full mask minus address 15. Multi-step deletion recovery permits the empty mask and every mask containing 16 whose other facts can derive 16.",
            "Within the supported masks, the Boolean condition that failure of row separation entails a fork excludes the empty mask. The implication from addresses 1 through 5 to a fork excludes the mask missing 15. Together they leave only the full mask.",
            "These are Boolean calculations on this table. Lean separately verifies its geometric interpretations. This enumeration does not establish uniqueness of the geometry."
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
    print("PASS  17 meanings and rules, 9 forward steps and 17 individual repairs")
    print("PASS  256 basis subsets, 131072 Boolean valuations and 11 minimal generating sets")


if __name__ == "__main__":
    main()
