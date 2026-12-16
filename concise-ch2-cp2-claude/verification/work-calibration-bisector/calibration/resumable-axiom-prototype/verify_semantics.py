"""Check source-level correspondence and actual sample results; never claim a full sweep."""
from pathlib import Path
from collections import Counter
from store import *

D=Path(__file__).resolve().parent
R=D.parents[3]

def main():
    full=load(D/'full-inventory-plan.json');sample=load(D/'sample-plan.json')
    main_report=R/'verification/concise-audit.json';main=load(main_report)
    need(file_sha(main_report)=='04b6c8df022ac43ce95c0e1b453a16589b54664d5f72ad4ab0669b2d99745e5f','Final main report changed')
    need(main['status']=='passed' and full['binding']['expected_inventory']==main['theorems'],'Full dry inventory differs')
    need(full['execution_authorized'] is False and full['binding']['selected_names']==main['theorems'],'Full plan execution/scope differs')
    for p in [full,sample]:need(object_sha(p['binding'])==p['binding_sha256'],'Bad binding digest')
    exporter=(R/'scripts/verification/ExportConciseDependencies.lean').read_text()
    worker=(D/'Worker.lean').read_text()
    memo=exporter[exporter.index('structure Node where'):exporter.index('def ownedModule')]
    need(memo in worker,'Memo algorithm differs from existing exporter')
    inventory_fragment='''    if (Name.mkSimple "Concise").isPrefixOf name then
      match info with
      | .thmInfo _ => publicNames := publicNames.push name
      | _ => pure ()'''
    need(inventory_fragment in worker and 'let builtin := (← Lean.collectAxioms name).qsort Name.lt' in worker,
         'Compiled inventory or built-in call changed')
    printer=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/src/lean/Lean/Elab/Print.lean')
    print_source=printer.read_text();start=print_source.index('private def printAxiomsOf');end=print_source.index('@[builtin_command_elab «printAxioms»]',start)
    need('let axioms ← collectAxioms constName' in print_source[start:end] and 'axioms.qsort Name.lt' in print_source[start:end],
         'Pinned #print-axioms semantics changed')
    records=read_records(D/'sample-state/records',sample)
    need(set(records)==set(sample['binding']['selected_names']) and len(records)==3,'Sample coverage incomplete')
    comparisons={n:{'worker_axioms':sorted(row['builtin_axioms']),'main_axioms':main['axiom_reports'][n],
                    'equal':sorted(row['builtin_axioms'])==main['axiom_reports'][n]} for n,row in records.items()}
    need(all(row['equal'] for row in comparisons.values()),'Fresh main/worker sample mismatch')
    results=[load(p) for p in sorted((D/'sample-state').glob('result-*.json'))]
    need(len(results)==3 and [r['previously_committed'] for r in results]==[0,1,3] and
         [len(r['newly_committed']) for r in results]==[1,2,0] and
         [r['returncode'] for r in results]==[-9,-9,0],'Interruption/resume sequence differs')
    need(Counter(n for r in results for n in r['newly_committed'])==Counter(records.keys()),'Repeated or omitted accepted queries')
    need(results[-1]['status']=='complete-partial-prototype-sample' and
         results[-1]['worker_complete_marker']['queried_count']==0 and all(r['input_hashes_revalidated'] for r in results),
         'Zero-pending completion or hash guard missing')
    requests=[load(p) for p in sorted((D/'sample-state').glob('request-*.json'))]
    need([len(r['pending_names']) for r in requests]==[3,2,0],'Resume repeated committed query requests')
    regressions=load(D/'store-regressions.json');need(regressions['status']=='passed' and regressions['case_count']==23,'Regressions failed')
    inputs={x['path']:x['sha256'] for x in sample['binding']['files']}
    need(all(inputs[str(R/p)]==h==file_sha(R/p) for p,h in main['source_sha256'].items()),'Main proof source drift')
    need(inputs[str(R/'scripts/check_concise.py')]==main['audit_script_sha256']==file_sha(R/'scripts/check_concise.py'),
         'Main checker drift')
    result={'status':'passed-source-correspondence-and-partial-execution','full_public_inventory':2848,
        'executed_unique_builtin_theorems':3,'full_resumable_sweep_executed':False,
        'builtin_memo_agreement':True,'fresh_main_sample_comparisons':comparisons,
        'actual_resume_sequence':{'pending_requests':[3,2,0],'durable_before':[0,1,3],'newly_committed':[1,2,0],
                                 'worker_exit_codes':[-9,-9,0]},
        'regression_cases':23,'main_report_sha256':file_sha(main_report),'main_source_count':111,
        'memo_definition_text_sha256':__import__('hashlib').sha256(memo.encode()).hexdigest(),
        'lean_printer_source_sha256':file_sha(printer),'worker_sha256':file_sha(D/'Worker.lean'),
        'full_plan_sha256':file_sha(D/'full-inventory-plan.json'),'sample_plan_sha256':file_sha(D/'sample-plan.json'),
        'argument':['The compiled inventory predicate and full current name set equal the existing checker.',
                    'Both #print axioms and the worker call the identical Lean.collectAxioms function on pinned imported declarations, with Name.lt sorting.',
                    'The existing cycle-safe memo implementation is copied byte-for-byte and compared to the built-in result for every pending theorem.',
                    'Atomic event transport and durable record commits preserve the exact name/axiom arrays; core and allowed-axiom guards remain.',
                    'For a complete full-scope ledger, exact coverage plus per-record built-in/memo agreement yields the same axiom_reports mapping as the original pass.',
                    'Resume reuses only completed, validated records under the identical input binding; partial scope never returns a full-sweep status.'],
        'limits':'Source-level semantic correspondence plus three actual compiled sample queries and interruption tests, not a formally verified Python implementation or an executed full sweep. Main all-owned and imported dependency audits remain separate and required.',
        'main_files_written':False,'original_files_written':False}
    atomic_json(D/'semantics-preservation.json',result)
    print(__import__('json').dumps({'status':result['status'],'executed_unique_builtin_theorems':3,
                                  'full_public_inventory':2848,'sha256':file_sha(D/'semantics-preservation.json')},indent=2))

if __name__=='__main__':main()
