import json,gzip,re
a=json.load(gzip.open('../work-intrinsic-return-closure/prior/audit.json.gz'))
r={n:(m,k,t,e) for n,m,k,t,e in a['entries']}
bad={'Nat','Bool'}
while True:
 prev=len(bad)
 bad.update([n for n,(m,k,t,e) in r.items() if any(i in bad for i in e)])
 if prev==len(bad): break
def brief(t):return ' '.join(re.sub(r'(?:\w+\.)+','',t).split())
def show(p):
 for n,(m,k,t,e) in r.items():
  t=brief(t);name=n.split('.')[-1]
  if p(name,m,k,t,n in bad):print('*' if n in bad else '+',m,name,t[:210])
