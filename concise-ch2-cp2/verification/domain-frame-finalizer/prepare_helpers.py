from pathlib import Path
D=Path(__file__).resolve().parent;O=Path('/private/tmp/CH2StructuralMembershipRoot/finalize')
s=(O/'checkpoint_common.py').read_text()
s=s.replace('structural-membership/radial-log','finite-child/domain/frame').replace("import json\n","import json\nfrom collections import Counter\n")
s=s.replace('integration-structural-membership-radial-log-','integration-domain-frame-')
a=s.index('NEW_PATHS = {');b=s.index('\n}',a)+2
s=s[:a]+'''NEW_PATHS = {
    'integration-empty-completeness-children.json': ['Concise/ConstructiveCompleteness.lean'],
    'integration-frame-completion.json': ['Concise/FrameCompletion.lean'],
    'integration-kernel-modulus.json': ['Concise/LogarithmDomain.lean', 'Concise/KernelModulus.lean'],
}'''+s[b:]
s=s.replace('completed two-row radial-log mapping','completed two-component mapping and separate ordinary-log domain clarification')
s=s.replace('len(current) == 99','len(current) == 102').replace('99-file checkpoint','102-file checkpoint')
s=s.replace("{'Concise/ConstructiveCompleteness.lean', 'Concise/RadialLogReadouts.lean'}","{'Concise/FrameCompletion.lean', 'Concise/LogarithmDomain.lean', 'Concise/KernelModulus.lean'}")
s=s.replace("{'Concise.lean', 'Concise/SolutionMembership.lean'}","{'Concise.lean', 'Concise/ConstructiveCompleteness.lean'}")
s=s.replace("    deps = read(V / 'concise-dependencies.json')","    need((len(snap['files']), len(copied)) == (1830, 461), 'Original/copied snapshot inventory changed')\n    deps = read(V / 'concise-dependencies.json')")
s=s.replace("need(sa['audit_script_sha256'] == sha(R / 'scripts/check_source_ledger.py'),","need(sa['audit_script_sha256'] == sha(R / 'scripts/check_source_ledger.py') == PINS['source_checker_sha256'],")
s=s.replace('(32, 131, 2)', '(32, 133, 3)').replace('components == 131','components == 133').replace('Expected radial whole/component/correction count missing','Expected domain component/correction count missing')
a=s.index("    all_pairs = by_id[");b=s.index("    need(len(ledger['environments'])",a)
s=s[:a]+'''    all_pairs = by_id['CDI:normalized-kernel-contrasts:proposition:kernel-modulus-from-pair-modulus']
    need(all_pairs['concise_status'] == 'open-to-map' and len(all_pairs['covered_components']) == 2,
         'All-pairs whole status or exact non-log component count changed')
    need({c['conjunction_clause'] for c in all_pairs['covered_components']} == {'first', 'second'} and
         all(c['declaration'] == 'Concise.KernelModulus.source_modulus_pair' and
             c['internal_solution_membership']['status'] == 'not-certified'
             for c in all_pairs['covered_components']), 'Non-log component scope changed')
    issue_rows = [x for x in ledger['unnumbered_inventory_scope']['CDI']['source_issues']
                  if x['id'] == 'CDI:issue:ordinary-logarithm-off-diagonal-domain']
    need(len(issue_rows) == 1, 'Missing or duplicate ordinary-log domain clarification')
    issue = issue_rows[0]; correction = issue['corrected_source_evidence']
    need(issue['classification'] == 'domain-clarification' and issue['source_status_transfer'] is False
         and issue['affected_named_assertion_status_preserved'] == 'open-to-map'
         and correction['source_status_transfer'] is False
         and correction['status'] == 'ordinary-finite-log-domain-clarification-proved-in-concise'
         and correction['internal_solution_membership']['status'] == 'not-certified',
         'Domain clarification wrongly transfers whole/internal proof status')
'''+s[b:]
s=s.replace('len(stages) == 76 and len({e[\'path\'] for e in stages}) == 76','len(stages) == 80 and len({e[\'path\'] for e in stages}) == 80')
a=s.index('    private_matches = {}');b=s.index("    structural = report[PINS['structural_audit_key']]",a)
s=s[:a]+'''    private_matches = {}
    for path, digest in PINS['owned_contract_evidence_sha256'].items():
        need(sha(rooted(path)) == digest, 'Preserved owned contract evidence changed: ' + path)
    for module, contract in PINS['owned_contracts'].items():
        actual = {x['name']: x for x in raw if x['module'] == module}
        need(actual.keys() == contract.keys(), 'Canonical/private owned census differs: ' + module)
        for n, expected in contract.items():
            x = actual[n]
            need(x['axioms_audited'] and x['kind'] == expected['kind'] and
                 sorted(x['axioms']) == expected['axioms'], 'Private/main kind or axiom disagreement: ' + n)
        private_matches[module] = {'private_declarations': len(contract), 'main_owned_declarations': len(actual),
            'main_owned_theorems': sum(x['kind'] == 'theorem' for x in actual.values()), 'shared_generated_owners': {}}
    cc = PINS['owned_contracts']['Concise.ConstructiveCompleteness']
    need(Counter(tuple(v['axioms']) for v in cc.values()) ==
         Counter({(): 2, ('Quot.sound','propext'): 5, ('Classical.choice','Quot.sound','propext'): 3}),
         'Completeness measured axiom histogram changed')
    need(by_name['Concise.ConstructiveCompleteness.children_from_derivations']['axioms'] == [],
         'Finite-child helper is not empty-axiom')
'''+s[b:]
s=s.replace("len(report['geometric_construction_audit']['routes']) == 183","len(report['geometric_construction_audit']['routes']) == 198")
a=s.index('    preserved_count = immutable_evidence()')
s=s[:a]+'''    domain = report['domain_frame_audit']
    new_modules = {'Concise.FrameCompletion': 22, 'Concise.LogarithmDomain': 24, 'Concise.KernelModulus': 6}
    need(set(domain['owned_modules']) == set(new_modules), 'Domain/frame module census changed')
    for module, count in new_modules.items():
        q = domain['owned_modules'][module]
        need(q['declaration_count'] == count and q['declarations'] == PINS['owned_contracts'][module],
             'Domain/frame owned report differs from exact private contract: ' + module)
    need((domain['logarithm_domain_routes'],domain['kernel_modulus_routes'],domain['frame_completion_routes']) == (6,4,5),
         'Domain/frame route partition changed')
    need(set(domain['routes']) == {x['root'] for x in PINS['domain_frame_routes']}, 'Domain/frame routes changed')
    for spec in PINS['domain_frame_routes']:
        pending, seen = [spec['root']], set()
        while pending:
            name = pending.pop()
            if name in seen: continue
            seen.add(name)
            need(name in by_name, 'Missing local dependency: ' + name)
            pending.extend(by_name[name]['type_references']); pending.extend(by_name[name]['body_references'])
        required = {n for n in spec['required'] if n.startswith(('Drk.', 'Concise.'))}
        forbidden = {n for n in spec['forbidden'] if n.startswith(('Drk.', 'Concise.'))}
        need(required <= seen and not forbidden.intersection(seen), 'Domain/frame local route failed: ' + spec['root'])
        need(not any(any(n.startswith(p) for p in spec['forbidden_prefixes']) or
                     any(f in n for f in spec['forbidden_name_fragments']) for n in seen), 'Forbidden route shortcut')
'''+s[a:]
s=s.replace("'structural_membership_routes': len(structural['routes'])}","'structural_membership_routes': len(structural['routes']),\n              'domain_frame_routes': len(domain['routes'])}")
(D/'checkpoint_common.py').write_text(s)
# Finalizer and final freshness preserve historical claims and append a new checkpoint only.
for name in ['finalize_checkpoint.py','check_final_freshness.py']:
 s=(O/name).read_text().replace('structural membership and radial log','finite-child, kernel-domain and frame')
 s=s.replace('pre_structural_membership_manifest','pre_domain_frame_manifest').replace('structural_membership_checkpoint','domain_frame_checkpoint').replace('structural_membership_successor_note','domain_frame_successor_note')
 s=s.replace('Concise/SolutionMembership.lean','Concise/ConstructiveCompleteness.lean').replace('verification/integration-structural-membership.json','verification/integration-empty-completeness-children.json')
 s=s.replace('len(stages) == 76','len(stages) == 80').replace('len(actually_linked) == 27','len(actually_linked) == 30').replace('reviewed twenty-seven','reviewed thirty').replace('exact three reviewed sources','exact four reviewed sources')
 s=s.replace('len(linked) == 30','len(linked) == 33').replace('Expected thirty linked','Expected thirty-three linked')
 s=s.replace('(99,76,76,0,30)','(102,80,80,0,33)').replace('(32,131,2)','(32,133,3)').replace("'staged_integrated':76","'staged_integrated':80")
 s=s.replace("'ledger_components': 131, 'checked_corrections': 2","'ledger_components': 133, 'checked_corrections': 3").replace("'source_components':131,'separate_corrections':2","'source_components':133,'separate_corrections':3")
 if name=='finalize_checkpoint.py':
  a=s.index('NOTE_SCOPE = (');b=s.index('\n\n\ndef get_field',a)
  s=s[:a]+'''NOTE_SCOPE = ('All ten previous ConstructiveCompleteness owned declaration types, universes and kinds are unchanged. '
              'Nine old bodies are unchanged; only children_from_derivations is replaced by exact finite-list equality transport, '
              'reducing its axiom set from propext/Quot.sound to empty. Full recognized-fragment completeness retains measured axioms. '
              'All earlier proof-body, ownership and axiom claims remain historical statements about their frozen predecessors.')'''+s[b:]
  s=s.replace("'preserved_membership_owned_types': 14, 'preserved_membership_source_headers': 12, 'membership_definition_preserved': True,","'preserved_completeness_owned_types': 10, 'preserved_other_completeness_bodies': 9,\n        'changed_completeness_bodies': 1, 'empty_axiom_finite_child_helper': True,\n        'unchanged_membership_owned_declarations': 18, 'unchanged_radial_log_owned_declarations': 26,")
  a=s.index("        'scope': 'Direct structural completeness and membership remove")
  b=s.index("}\n    changes[R / RECONCILIATION]",a)
  s=s[:a]+"        'scope': 'One finite-child completeness proof now has empty axioms; exact inherited types and all other bodies remain. Frame-completion invariance retains a supplied complex-linear map fixing the number line vector-pointwise and all-node validity. Actual all-pairs kernel modulus covers both physical faces, while ordinary finite logarithms retain the exact nonzero guard; the compact zero case is a domain clarification, not a totalized-log refutation. Whole source/internal certification and scalar/module/analytic foundations remain separate.'"+s[b:]
 else:
  s=s.replace("'source_files'], rec['staged_total']", "'source_files'], rec['staged_total']")
 (D/name).write_text(s)
print('Prepared common/finalizer/freshness source; not executed')
