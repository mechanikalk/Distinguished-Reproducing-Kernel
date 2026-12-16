"""Check the archived finite-row source and the saved replay records offline. Does not run Lean."""
import sys
import json
import re
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay_scope import HERE, PIN, PROMISES, baseline, make_source, require, sha

EVIDENCE = {
    'scope-audit.json': '0abee8f0faa606cba76bf09770eb5f31be307ad4b0a421812bb7f5d4b75b8c89',
    'scope-replay.log': 'a534875b49712481ba967095a234b158a115a33bf6f1534339324306a2c20e82',
    'scope-input.txt': '21e131c94565989ab65234636d53cc67eee468b12fdbb6cabb63ee585217b734',
    'replay_scope.py': 'a141bcd8d4c4fe0e249ae5b22c14794c8bbb1c0b6a26ec89660c876f07323af1',
    'Finite.txt': 'c6b42bc529c47af3c37eaae93821041dd35b971194d35eaba62614380d26aec4',
}


def main():
    for path, digest in EVIDENCE.items():
        require(sha((HERE / path).read_bytes()) == digest, 'finite-row evidence ' + path)
    p = baseline()
    src = make_source(p)
    a = json.loads((HERE / 'scope-audit.json').read_text())
    log = (HERE / 'scope-replay.log').read_text().splitlines()
    require(src == (HERE / 'scope-input.txt').read_text() and a['input_sha256'] == sha(src.encode())
            and a['archive'] == PIN, 'source reconstruction')
    require(a['sources'] == {f: EVIDENCE[f] for f in ('Finite.txt', 'replay_scope.py')}, 'source hashes')
    old = ['Concise.ConstructiveScope.' + n for n in re.findall(r'^#print axioms (\S+)$', p['scope'], re.M)]
    require(a['checked_by_print'] == old + list(p['roots']), 'axiom print coverage')
    expected, rows = p['roots'], a['rows']
    require(len(rows) == len(expected) and {r['name']: r['kind'] for r in rows} == expected, 'finite-row declarations')
    require(all(r['type'] and r['module'] == 'ScopeRows' and r['axioms'] == []
                and r['is_theorem'] == (r['kind'] == 'theorem') for r in rows), 'root checks')
    require(a['theorems'] == sum(r['is_theorem'] for r in rows) == 33, 'theorem roots')
    owners = {n: m for n, m, kind in a['entries']}
    kinds = {n: k for n, m, k in a['entries']}
    require(len(owners) == len(a['entries']) == a['declarations'], 'unique entries')
    require(set(kinds.values()) <= {'theorem', 'definition', 'inductive', 'constructor', 'recursor'}, 'kernel kinds')
    require(set(owners.values()) == set(a['owners']) and a['excluded'] == p['excluded']
            and set(a['excluded']).isdisjoint(a['owners']), 'excluded dependencies')
    require(set(owners).isdisjoint(p['old'] | {'Classical.choice', 'Quot.sound', 'propext', 'sorryAx'}),
            'old proofs or axioms')
    require(all(owners[n] == 'ScopeRows' and kinds[n] == k for n, k in expected.items()), 'owner inventory')
    direct = set(a['legacy'])
    require(set(expected) <= direct <= set(owners), 'direct roots')
    require(not any(n.startswith(('Concise.FieldModel.', 'Concise.ClaudeModel.')) for n in direct), 'field boundary')
    require(set(a['legacyOwners']) == {owners[n] for n in direct}, 'root owner coverage')
    external = {(n, m, k) for n, m, k in a['entries'] if m.startswith(('Drk.', 'Batteries.', 'Mathlib.'))}
    require(external == {(n, m, k) for n, m, k, t in a['external'] if t} and
            len(a['external']) == len(external), 'library declaration inventory')
    require({n for n, m, k in external if m.startswith('Mathlib.')} ==
            {'Function.update', 'Function.update_of_ne', 'Function.update_self', 'Nat.pair', 'Nat.unpair'},
            'Mathlib footprint')
    require(a['imports'] == a['trust'] == 0 and a['control_rejected'] and 'Corrupted proof rejected' in log,
            'kernel replay configuration')
    proofs = sum(k == 'theorem' for k in kinds.values())
    require(proofs == a['proofs'] and a['checked'] == len(owners) + len(set(a['generated']))
            and set(owners).isdisjoint(a['generated']), 'replay totals')
    require(f"Checked {a['checked']} declarations at trust level zero." in log, 'kernel size')
    require(a['memberships'] == [l for l in log if ' memberships each ' in l] and len(a['memberships']) == 3
            and all(l.startswith(f'Verified {proofs} {tag} memberships each')
                    for tag, l in zip(PROMISES, a['memberships'])), 'membership passes')
    print(f"Checked finite-row evidence for {len(rows)} roots, {proofs} proofs and {a['checked']} kernel declarations.")


if __name__ == '__main__':
    main()
