"""Independently parse the Lean program, replay its traces, and check omissions."""
import ast
from itertools import combinations
import re
from check_entrypoint import W, read, require

scope = read(W / "journal.json")
source = (W / "NativeReplayProgram.lean").read_text()
meaning = (W / "NativeReplayMeaning.lean").read_text()
steps = (W / "NativeReplayPure.lean").read_text()
facts = set(range(35))
assertions = {int(n): term for n, term in re.findall(r"^  \| (\d+) => (.+)$", meaning, re.M)}
require(set(assertions) == facts and "| _ => False" in meaning, "interpretation")
rules = [(ast.literal_eval(body), int(head), title) for body, head, title in
         re.findall(r"^  \((\[[\d,]+\]),(\d+)\),? -- (.*)$", source, re.M)]
routes = {key: ast.literal_eval(xs) for key, xs in
          re.findall(r"^  \| \.(\w+) => (\[[\d,]+\])$", source, re.M)}
require(routes == scope["routes"] and len(routes) == 3, "routes")
require(len(rules) == len(scope["rules"]) == 37, "table size")
require(len(scope["claims"]) == len(facts), "claim count")
for j, (body, head, title) in enumerate(rules):
    require(body and head not in body and set(body) <= facts, j)
    require(scope["rules"][j] == dict(index=j, premises=body, head=head), j)
    require(scope["claims"][head] == dict(id=head, name=title, statement=assertions[head]), title)
rank = ast.literal_eval(re.search(r"^    (\[[0-9,]+\])$", steps, re.M)[1])
require(len(rank) == 35 and rank[14] == 0, "rank")
for body, head, _ in rules:
    require(head == 14 or any(rank[j] < rank[head] for j in body), head)
for n in facts:
    require(any(n == head and (head == 14 or all(rank[j] < rank[head] for j in body))
                for body, head, _ in rules), n)


def saturate(xs):
    reached, proof = set(xs), []
    while True:
        for j, (body, head, _) in enumerate(rules):
            if head not in reached and set(body) <= reached:
                proof.append(j)
                reached.add(head)
                break
        else:
            return reached, proof


def accepts(xs, proof):
    known = set(xs)
    for j in proof:
        if not 0 <= j < len(rules):
            return False
        body, head, _ = rules[j]
        if not set(body) <= known:
            return False
        known.add(head)
    return known == facts


require(saturate([]) == (set(), []), "empty closure")
expected = list(routes.items()) + [(f"remove {n}", sorted(facts - {n})) for n in range(35)]
require(len(scope["certificates"]) == len(expected), "trace count")
for (label, start), entry in zip(expected, scope["certificates"]):
    reached, proof = saturate(start)
    require(entry == dict(task=label, input=start, proof=proof), label)
    require(reached == facts and len(proof) + len(start) == 35, label)
    require(accepts(start, proof) and not accepts(start, proof[:-1]), label)
    require(not accepts(start, [len(rules)]) and not accepts(start, []), label)

count = 0
for base in routes.values():
    for k in range(len(base) + 1):
        for ids in combinations(base, k):
            reached, _ = saturate(ids)
            require((14 in reached) == (reached == facts) == (k == len(base)), ids)
            count += 1

alternates = {n: [j for j in range(len(rules)) if accepts(facts - {n}, [j])] for n in facts}
require({n: js for n, js in alternates.items() if len(js) != 1} == {3: [3, 35], 4: [4, 36]},
        "alternative proofs")
print("PASS  35 interpreted addresses, 37 proper rules, both rank conditions")
print(f"PASS  38 complete derivations, {count} basis subsets and all single-step repairs")
