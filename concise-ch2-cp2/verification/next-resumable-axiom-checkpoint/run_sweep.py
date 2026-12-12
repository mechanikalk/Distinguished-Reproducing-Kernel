"""Unapplied prototype. One Lean launch per resume, with durable per-theorem commits."""
from pathlib import Path
import argparse
import fcntl
import os
import subprocess
import time
from store import *

D=Path(__file__).resolve().parent

def run(plan_path,state,stop_after=0):
    plan=load(plan_path)
    b=validate_plan(plan)
    need(plan['execution_authorized'] is True,'Inventory-only plan is not authorized for execution')
    state=state.resolve()
    need(state.is_relative_to(D.resolve()),'Prototype writes must remain in private directory')
    state.mkdir(exist_ok=True)
    with (state/'lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        manifest=state/'binding.json'
        if manifest.exists():
            need(load(manifest)==plan,'Resume plan differs from durable manifest')
        else: atomic_json(manifest,plan)
        records=state/'records';records.mkdir(exist_ok=True);sync_dir(state)
        before=read_records(records,plan)
        pending=[n for n in b['selected_names'] if n not in before]
        runid=str(time.time_ns())
        ack_directory=state/('ack-'+runid);ack_directory.mkdir();sync_dir(state)
        request={'binding_sha256':plan['binding_sha256'],'expected_inventory':b['expected_inventory'],
                 'pending_names':pending,'ack_directory':str(ack_directory)}
        request_path=state/('request-'+runid+'.json');atomic_json(request_path,request)
        events=state/('events-'+runid);events.mkdir();sync_dir(state)
        env=dict(os.environ,LEAN_PATH=b['lean_path'],LEAN_NUM_THREADS='1',
                 RESUMABLE_AXIOM_REQUEST=str(request_path),RESUMABLE_AXIOM_EVENT_DIR=str(events))
        command=[b['lean_executable'],'-DwarningAsError=true','-R',str(D),str(D/'Worker.lean')]
        start=time.monotonic();committed=[];header_seen=False;complete=None;stopped=False
        logpath=state/('worker-'+runid+'.log')
        with logpath.open('w') as log:
            proc=subprocess.Popen(command,cwd=D,env=env,stdout=log,stderr=subprocess.STDOUT,
                                  text=True,close_fds=True)
            try:
                sequence=0
                while True:
                    path=events/(str(sequence)+'.json')
                    if not path.exists():
                        if proc.poll() is not None:
                            raise ValueError('Worker ended before exact completion; see '+str(logpath))
                        time.sleep(0.01)
                        continue
                    need(path.is_file() and not path.is_symlink(),'Invalid worker event path')
                    value=load(path);sequence+=1
                    if value['kind']=='inventory':
                        need(not header_seen and not committed and value==b['compiled_inventory'],
                             'Compiled inventory/toolchain/artifact paths differ')
                        header_seen=True
                    elif value['kind']=='theorem':
                        need(header_seen and complete is None,'Theorem outside inventory/completion sequence')
                        need(value['name'] in pending and value['name'] not in committed,'Unexpected/duplicate query')
                        save_record(records,value,plan)
                        committed.append(value['name'])
                        if stop_after and len(committed)>=stop_after:
                            stopped=True;proc.kill();break
                        atomic_json(ack_directory/(str(len(committed)-1)+'.json'),
                                    {'binding_sha256':plan['binding_sha256'],'name':value['name']})
                    else:
                        need(value['kind']=='complete' and header_seen and complete is None,'Invalid worker marker')
                        need(value['binding_sha256']==plan['binding_sha256'] and
                             value['queried_count']==len(pending)==len(committed),'Incomplete worker coverage')
                        complete=value
                        break
                returncode=proc.wait(timeout=30)
            except BaseException:
                if proc.poll() is None: proc.kill()
                proc.wait(timeout=30)
                raise
        if not stopped:
            need(logpath.read_text().strip()=='','Unexpected Lean diagnostic in completed worker')
        validate_plan(plan)  # drift invalidates completion; retained evidence remains explicitly partial
        after=read_records(records,plan)
        need(set(after)==set(before)|set(committed),'Durable record set differs')
        if stopped:
            status='interrupted-partial-prototype'
        else:
            need(returncode==0 and complete is not None and set(after)==set(b['selected_names']),
                 'No successful complete exact-coverage result')
            status=('complete-public-theorem-sweep' if b['scope']=='full-public-theorem-sweep'
                    else 'complete-partial-prototype-sample')
        result={'status':status,'binding_sha256':plan['binding_sha256'],'scope':b['scope'],
                'full_public_count':len(b['expected_inventory']),'selected_count':len(b['selected_names']),
                'previously_committed':len(before),'newly_committed':committed,'durable_total':len(after),
                'returncode':returncode,'worker_complete_marker':complete,'elapsed_seconds':time.monotonic()-start,
                'startup_count_this_resume':1,'input_hashes_revalidated':True,
                'axiom_reports':{n:sorted(row['builtin_axioms']) for n,row in sorted(after.items())}}
        atomic_json(state/('result-'+runid+'.json'),result)
        if not stopped: atomic_json(state/'complete.json',result)
        print(__import__('json').dumps(result,indent=2))
        return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--plan',type=Path,required=True)
    p.add_argument('--state',type=Path,required=True);p.add_argument('--stop-after',type=int,default=0)
    a=p.parse_args();run(a.plan,a.state,a.stop_after)
