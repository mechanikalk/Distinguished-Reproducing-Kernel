"""Check the archived search source and the saved replay records offline. Does not run Lean."""
import sys
import json
import re
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay_search import HERE, PIN, PROMISES, baseline, make_source, require, sha

EVIDENCE = {
    'search-audit.json': '8a3ff11f4d89337bf86dc86df5e263f5affab60e53ffd426e3adb26f49634ac0',
    'search-replay.log': 'bc0bf39f59a1a2ef5402ec7d0ecd310dcae21cde54f1a98b087be7f0ed8dcf9f',
    'search-input.txt': '00b3f6d9bd176ff01d31963eff707c49a48241c570e6342c9292e9326b9ffdb8',
    'replay_search.py': '8683cc980f069045062d3c38e7052f9faa714ba53386517865e1aff8fa3ac3e8',
    'Search.txt': 'fa65c40d0cfea107192d218cf4f543b31a1937167dfbc63f2f390a7e2627cdd8',
}


def main():
    for path, digest in EVIDENCE.items():
        require(sha((HERE / path).read_bytes()) == digest, 'search evidence ' + path)
    p = baseline()
    src = make_source(p)
    a = json.loads((HERE / 'search-audit.json').read_text())
    log = (HERE / 'search-replay.log').read_text().splitlines()
    require(src == (HERE / 'search-input.txt').read_text() and a['input_sha256'] == sha(src.encode())
            and a['archive'] == PIN, 'source reconstruction')
    require(a['sources'] == {f: EVIDENCE[f] for f in ('Search.txt', 'replay_search.py')}, 'source hashes')
    old = ['Concise.ConstructiveScope.' + n for n in re.findall(r'^#print axioms (\S+)$', p['scope'], re.M)]
    require(a['checked_by_print'] == old + list(p['roots']), 'axiom print coverage')
    expected, rows = p['roots'], a['rows']
    require(len(rows) == len(expected) and {r['name']: r['kind'] for r in rows} == expected, 'search declarations')
    require(all(r['type'] and r['module'] == 'Search' and r['axioms'] == []
                and r['is_theorem'] == (r['kind'] == 'theorem') for r in rows), 'root checks')
    require(a['theorems'] == sum(r['is_theorem'] for r in rows) == 15, 'theorem roots')
    owners = {n: m for n, m, kind in a['entries']}
    kinds = {n: k for n, m, k in a['entries']}
    require(len(owners) == len(a['entries']) == a['declarations'], 'unique entries')
    require(set(kinds.values()) <= {'theorem', 'definition', 'inductive', 'constructor', 'recursor'}, 'kernel kinds')
    require(set(owners.values()) == set(a['owners']) and a['excluded'] == p['excluded']
            and set(a['excluded']).isdisjoint(a['owners']), 'excluded dependencies')
    require(set(owners).isdisjoint(p['old'] | {'Classical.choice', 'Quot.sound', 'propext', 'sorryAx'}),
            'old proofs or axioms')
    require(all(owners[n] == 'Search' and kinds[n] == k for n, k in expected.items()), 'owner inventory')
    direct, generic = set(a['legacy']), set(a['general'])
    model = p['ns'] + '.scGeo_model'
    require(set(expected) <= direct <= set(owners) and set(expected) - {model} <= generic <= direct
            and model not in generic, 'model-independent roots')
    require(not any(n.startswith(('Concise.FieldModel.', 'Concise.ClaudeModel.')) for n in generic), 'field boundary')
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
    print(f"Checked search evidence for {len(rows)} roots, {proofs} proofs and {a['checked']} kernel declarations.")


if __name__ == '__main__':
    main()
