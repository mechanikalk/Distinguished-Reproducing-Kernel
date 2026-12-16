"""Read-only constructor scan; no Lean invocation or proof regeneration."""
from pathlib import Path
from collections import Counter
from functools import lru_cache
import hashlib, json, re

D = Path(__file__).resolve().parent
R = D.parents[2]
J = R / 'verification/work-native-joint-specification'
F = J / 'compositional-accepted/checkpoint'
E = J / 'compositional-emission/context-cached/emission-raw.json'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
manifest = read(F / 'manifest.json')
data = read(E)
entries = {e['name']: e for e in data['entries']}
nodes = data['nodes']
pins = {str(E): sha(E), str(F / 'manifest.json'): sha(F / 'manifest.json'), str(Path(__file__)): sha(__file__)}

def frozen(rel):
    p = F / rel
    assert sha(p) == manifest['files'][rel]
    pins[str(p)] = sha(p)
    return p.read_text()

blocks = {}
for i in range(36):
    text = frozen(f'evidence/candidate/NativeJointCompositionalChunk{i:03d}.lean')
    for match in re.finditer(r'(?m)^(?:def|theorem) (cData\d+|cProof\d+|cAccepted\d+) [^\n]*\n', text):
        name = match.group(1)
        assert name not in blocks
        end = text.find('\n', match.end())
        if end < 0: end = len(text)
        blocks[name] = text[match.start():end + 1]
assert len(nodes) == 569 and data['root'] == 568
for name, entry in entries.items():
    if entry['kind'] in ['data', 'proof']:
        assert blocks[name] == entry['source'], name
    else:
        assert blocks[name].splitlines()[0] == entry['source'].splitlines()[0], name
for n in nodes:
    expected = f'theorem cAccepted{n["id"]} : checkTyped inferRule {n["gamma"]} {n["delta"]} {n["target"]} cProof{n["id"]} = true :='
    assert blocks[f'cAccepted{n["id"]}'].splitlines()[0] == expected

literal = frozen('evidence/candidate/NativeJointSpecificationLiteral.lean')
frozen('evidence/candidate/NativeJointCompositionalIdentity.lean')
frozen('evidence/candidate/NativeJointCompositionalAccepted.lean')

def parse(s):
    tokens = re.findall(r'[()\[\],]|[^\s()\[\],]+', s)
    index = 0
    def expr():
        nonlocal index
        token = tokens[index]; index += 1
        if token in ('(', '['):
            close = ')' if token == '(' else ']'; children = []
            while tokens[index] != close:
                if tokens[index] == ',': index += 1; continue
                children.append(expr())
            index += 1
            return tuple(children) if token == '(' else ['LIST', *children]
        return int(token) if token.isdigit() else token
    result = expr()
    assert index == len(tokens)
    return result

def occurrences(tree, tag):
    if not isinstance(tree, (tuple, list)): return 0
    return int(bool(tree) and tree[0] == tag) + sum(occurrences(x, tag) for x in tree[1:])

@lru_cache(None)
def expanded(name):
    body = entries[name]['source'].split(':=', 1)[1].strip()
    return re.sub(r'\bcData\d+\b', lambda m: expanded(m.group()), body)

@lru_cache(None)
def typed_inverse_count(name):
    body = entries[name]['source'].split(':=', 1)[1]
    return len(re.findall(r'(?<![\w.])\.inv\b', body)) + sum(
        typed_inverse_count(n) for n in re.findall(r'\bcData\d+\b', body))

constructors = Counter()
def scan_arithmetic(proof, record, path=()):
    tag = proof[0]; constructors[tag] += 1
    if tag == '.ideal':
        a, b, multipliers = proof[1:]
        record['ideals'].append({'path': list(path), 'left_inverse_terms': occurrences(a, '.inv'),
            'right_inverse_terms': occurrences(b, '.inv'),
            'multiplier_inverse_terms': sum(occurrences(x, '.inv') for x in multipliers[1:]),
            'multipliers': len(multipliers) - 1})
    elif tag == '.refl':
        record['reflexivity_inverse_terms'] += occurrences(proof[1], '.inv')
    elif tag == '.premise':
        pass
    else:
        assert tag in ['.symm', '.neg', '.inv', '.conj', '.trans', '.add', '.mul']
        if tag == '.inv': record['inverse_congruence_paths'].append(list(path))
        for i, child in enumerate(proof[1:]): scan_arithmetic(child, record, path + (i,))

scalar_records = []; scalar_codes = []; rules = Counter()
key = 'Concise.NativeJointScalarReflectionCore.RuleCode.mk'
for n in nodes:
    if n['tag'] != 'rule': continue
    source = entries[f'cProof{n["id"]}']['source']
    body = source.split(':=', 1)[1].strip()
    if key not in source:
        if body.startswith('(.rule (.inl (.inr (.inl '): rules['normalization'] += 1
        elif body.startswith('(.rule (.inl (.inr (.inr '): rules['computation'] += 1
        elif body.startswith('(.rule (.inr '): rules['finite'] += 1
        else: raise AssertionError(body[:120])
        continue
    rules['scalar'] += 1
    code = parse(body)[1][1][1]
    assert code[0] == key and len(code) == 7
    scalar_codes.append(code)
    atoms, equation_ids, guard_ids, arithmetic, left, right = code[1:]
    delta_names = parse(entries[n['delta']]['source'].split(':=', 1)[1])[1:]
    selected = [{'index': i, 'formula': delta_names[i], 'inverse_terms': typed_inverse_count(delta_names[i]),
                 'expanded_typed_formula': expanded(delta_names[i])} for i in equation_ids[1:]]
    record = {'node_id': n['id'], 'gamma': n['gamma'], 'delta': n['delta'], 'target': n['target'],
              'equation_indices': equation_ids[1:], 'guard_indices': guard_ids[1:],
              'selected_equations': selected, 'raw_atom_inverse_terms': sum(occurrences(x, '.inv') for x in atoms[1:]),
              'raw_left_inverse_terms': occurrences(left, '.inv'), 'raw_right_inverse_terms': occurrences(right, '.inv'),
              'ideals': [], 'inverse_congruence_paths': [], 'reflexivity_inverse_terms': 0,
              'frozen_proof_definition_sha256': hashlib.sha256(blocks[f'cProof{n["id"]}'].encode()).hexdigest()}
    scan_arithmetic(arithmetic, record)
    scalar_records.append(record)

# Extract the same twelve constructor records directly from the original raw literal.
literal_codes = []
for match in re.finditer(re.escape(key), literal):
    start = literal.rfind('(', 0, match.start()); depth = 0; end = start
    while end < len(literal):
        if literal[end] == '(': depth += 1
        elif literal[end] == ')': depth -= 1
        end += 1
        if depth == 0: break
    literal_codes.append(parse(literal[start:end]))
assert literal_codes == scalar_codes
assert len(scalar_records) == 12 and sum(rules.values()) == 74
assert all(r['guard_indices'] == [] for r in scalar_records)
assert all(e['inverse_terms'] == 0 for r in scalar_records for e in r['selected_equations'])
assert all(a['left_inverse_terms'] == a['right_inverse_terms'] == a['multiplier_inverse_terms'] == 0
           for r in scalar_records for a in r['ideals'])

report = {'status': 'read-only-constructor-scan-passed', 'proof_nodes': len(nodes), 'root_node': data['root'],
    'rule_leaf_counts': dict(rules), 'scalar_leaves': len(scalar_records), 'nonempty_guard_leaves': [],
    'arithmetic_proof_constructor_counts': dict(constructors), 'selected_equation_occurrences': sum(len(r['selected_equations']) for r in scalar_records),
    'all_selected_equations_inverse_free_syntactically': True, 'all_ideal_endpoints_and_multipliers_inverse_free_syntactically': True,
    'arithmetic_inverse_congruences': sum(len(r['inverse_congruence_paths']) for r in scalar_records),
    'arithmetic_reflexivity_inverse_terms': sum(r['reflexivity_inverse_terms'] for r in scalar_records),
    'scalar_records': scalar_records, 'bound_files': pins,
    'binding': 'All 35,965 data definitions and 569 proof definitions match frozen compiled chunk sources exactly. All 569 checked context/target headers match their frozen acceptance theorem headers. All 12 scalar records additionally match direct extraction from the frozen original raw literal in order.',
    'scope': 'Untrusted read-only finite syntax diagnostic, not a new Lean theorem. The forthcoming kernel guard-free predicate/theorem is still required for the new semantic transport. No new rule, changed certificate, numeral encoding, chunk source, build, or broad dependency audit was performed.',
    'interpretation_limit': 'Inverse congruence supports any total inverse-labelled function. This does not construct multiplicative inverses or establish a field.'}
out = D / 'scan.json'
assert not out.exists()
out.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': report['status'], 'report_sha256': sha(out), 'rules': dict(rules),
                  'scalar_leaves': 12, 'ideal_leaves': constructors['.ideal'], 'inverse_congruences': constructors['.inv']}))
