"""Check the archived unique-search source and the saved replay records offline. Does not run Lean."""
import sys
import json
import re
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay_search import HERE, PIN, PROMISES, baseline, make_source, require, sha

EVIDENCE = {
    'Unique.lean': '9a4dddbaedbf4235ea645d1a53eb80384f0c0f16d6fb12b911a8d4eacd66f4e7',
    'replay_search.py': 'c72086db870710565c6975870dc7da0889d466c94240fe02ed306e0af19e699e',
    'search-audit.json': 'a77945854b1283715a13fc60b397c38a3626438e8efd40900017d1a8606be13e',
    'search-replay.log': 'dc863ab6abbb634a23c88f97512871a833b5338db4c8b6f891528c45cc707753',
    'search-input.txt': 'cd4afad5adf467625c5295358e3a59687e6c4251c22d48bd0835eb9c42766dfb',
}


def check():
    for path, digest in EVIDENCE.items():
        require(sha((HERE / path).read_bytes()) == digest, 'unique-search evidence ' + path)
    p = baseline()
    src = make_source(p)
    a = json.loads((HERE / 'search-audit.json').read_text())
    log = (HERE / 'search-replay.log').read_text().splitlines()
    require(src == (HERE / 'search-input.txt').read_text() and a['input_sha256'] == sha(src.encode())
            and a['archive'] == PIN, 'source reconstruction')
    require(a['sources'] == {f: EVIDENCE[f] for f in ('Unique.lean', 'replay_search.py')}, 'source hashes')
    old = ['Concise.ConstructiveScope.' + n for n in re.findall(r'^#print axioms (\S+)$', p['scope'], re.M)]
    require(a['checked_by_print'] == old + list(p['roots']), 'axiom print coverage')
    require(a['newly_proved'] == [] and [r[0] for r in a['targets']] == p['targets'] and
            all(t == name.replace('Scope.', 'Scope.scOne_') and raw for name,t,raw in a['targets']) and
            'Checked exact historical types for derivation and complete' in log, 'exact historical binder checks')
    expected, rows = p['roots'], a['rows']
    require(len(rows) == len(expected) and {r['name']: r['kind'] for r in rows} == expected, 'unique-search declarations')
    require(all(r['type'] and r['module'] == 'UniqueSearch' and r['axioms'] == []
                and r['is_theorem'] == (r['kind'] == 'theorem') for r in rows), 'root checks')
    require(a['theorems'] == sum(r['is_theorem'] for r in rows) == 33, 'theorem roots')
    owners = {n: m for n, m, kind in a['entries']}
    kinds = {n: k for n, m, k in a['entries']}
    require(len(owners) == len(a['entries']) == a['declarations'], 'unique entries')
    require(set(kinds.values()) <= {'theorem', 'definition', 'inductive', 'constructor', 'recursor', 'opaque'} and
            {n: owners[n] for n,k in kinds.items() if k == 'opaque'} == {'Lean.opaqueId': 'Init.Core'},
            'only the kernel-checked opaque identity function')
    require(set(owners.values()) == set(a['owners']) and a['excluded'] == p['excluded']
            and set(a['excluded']).isdisjoint(a['owners']), 'excluded dependencies')
    require(set(owners).isdisjoint(p['old'] | {'Classical.choice', 'Quot.sound', 'propext', 'sorryAx'}),
            'old proofs or axioms')
    require(all(owners[n] == 'UniqueSearch' and kinds[n] == k for n, k in expected.items()), 'owner inventory')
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
    print(f"Checked unique-search evidence for {len(rows)} roots, {proofs} proofs and {a['checked']} kernel declarations.")
    return a


if __name__ == '__main__':
    check()
