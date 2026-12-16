"""Check the archived record obstruction source and the saved replay records offline. Does not run Lean."""
import sys
import json
import re
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay_legacy import HERE, PIN, PROMISES, baseline, make_source, require, sha

EVIDENCE = {
    "Record.lean": "633b28235c5ef41b9484928cdacd0da2c7a578ca4f03a670009a93ab2e7200b9",
    "replay_legacy.py": "429093a992f622b6b3fd5c061e107f1a47cccaf26cbedace74427ba79e827280",
    "legacy-audit.json": "b0c72396a4e344aa89492a759e7326bfd5c34bb52e4eca873450279635d9b622",
    "legacy-replay.log": "7b954c75e332c094d51ecf82b1555346bd763d24e7c47dca4a2d643c222d8164",
    "legacy-input.txt": "bf05ea58c7ff5266a317fc65956d563b9bac06e12a289b2f51811eb4ad70c38c"
}


def check():
    for path, digest in EVIDENCE.items():
        require(sha((HERE / path).read_bytes()) == digest, 'record obstruction evidence ' + path)
    p = baseline()
    src = make_source(p)
    a = json.loads((HERE / 'legacy-audit.json').read_text())
    log = (HERE / 'legacy-replay.log').read_text().splitlines()
    require(src == (HERE / 'legacy-input.txt').read_text() and a['input_sha256'] == sha(src.encode())
            and a['archive'] == PIN, 'source reconstruction')
    require(a['sources'] == {f: EVIDENCE[f] for f in ('Record.lean', 'replay_legacy.py')}, 'source hashes')
    old = ['Concise.ConstructiveScope.' + n for n in re.findall(r'^#print axioms (\S+)$', p['scope'], re.M)]
    require(a['checked_by_print'] == old + list(p['roots']), 'axiom print coverage')
    require(a['newly_proved'] == [] and [r[0] for r in a['targets']] == p['targets'] and
            all(t == name.replace('Scope.', 'Scope.scOne_') and raw for name,t,raw in a['targets']) and
            'Checked exact historical types for derivation and complete' in log, 'exact historical binder checks')
    expected, rows = p['roots'], a['rows']
    require(len(rows) == len(expected) and {r['name']: r['kind'] for r in rows} == expected, 'record obstruction declarations')
    require(all(r['type'] and r['module'] == 'RecordLimit' and r['axioms'] == []
                and r['is_theorem'] == (r['kind'] == 'theorem') for r in rows), 'root checks')
    require(a['theorems'] == sum(r['is_theorem'] for r in rows) == 5, 'theorem roots')
    owners = {n: m for n, m, kind in a['entries']}
    kinds = {n: k for n, m, k in a['entries']}
    require(len(owners) == len(a['entries']) == a['declarations'], 'unique entries')
    require(set(kinds.values()) <= {'theorem', 'definition', 'inductive', 'constructor', 'recursor'} and
            {n: owners[n] for n,k in kinds.items() if k == 'opaque'} == {},
            'opaque declarations')
    require(set(owners.values()) == set(a['owners']) and a['excluded'] == p['excluded']
            and set(a['excluded']).isdisjoint(a['owners']), 'excluded dependencies')
    require(set(owners).isdisjoint(p['old'] | {'Classical.choice', 'Quot.sound', 'propext', 'sorryAx'}),
            'old proofs or axioms')
    require(all(owners[n] == 'RecordLimit' and kinds[n] == k for n, k in expected.items()), 'owner inventory')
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
    print(f"Checked record obstruction evidence for {len(rows)} roots, {proofs} proofs and {a['checked']} kernel declarations.")
    return a


if __name__ == '__main__':
    check()
