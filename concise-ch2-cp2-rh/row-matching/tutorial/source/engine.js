// The coordinates in this file are in a 1280 by 720 logical board.
// No images or network fonts are required.
function draw(ctx,beat,elapsed,index) {
  const c=ctx, W=1280,H=720, s=beat.scene,n=Number(beat.id.split('.')[1]),
    p=Math.min(1,elapsed/Math.max(.1,beat.spokenDuration||beat.duration||5)),
    ink='#f5f5ef',paper='#0b1220',muted='#aabbd2',grid='#36455e',sea='#5ae6cd',
    corn='#ffcf72',blue='#a9adff',red='#ff9586', pale='#defbf6', bg='#101c2d',
    Q=['010','101','010'],R=['101','010','101'],Q4=['0100','1010','0100','0000'],R4=['1010','0100','1010','0001'];
  const clamp=v=>Math.min(1,Math.max(0,v)),ease=v=>(v=clamp(v),v*v*(3-2*v)),
    go=(a=0,b=1)=>ease((p-a)/(b-a)),mix=(x,y,u)=>x+(y-x)*u,
    pulse=(a=0,b=1)=>Math.sin(Math.PI*clamp((p-a)/(b-a))),
    tr=(x,y,u,bulge=0)=>[mix(x[0],y[0],u),mix(x[1],y[1],u)-bulge*Math.sin(u*Math.PI)],
    alpha=(a,f)=>{if(a<=0)return;c.save();c.globalAlpha*=clamp(a);f();c.restore()};
  function txt(t,x,y,size=32,color=ink,opt=''){
    c.save();c.fillStyle=color;
    let face=opt.includes('m')?'Georgia, "Times New Roman", serif':'"Avenir Next", "Helvetica Neue", Arial, sans-serif';
    c.font=(opt.includes('i')?'italic ':'')+(opt.includes('b')?'600 ':'400 ')+size+'px '+face;
    c.textAlign=opt.includes('l')?'left':opt.includes('r')?'right':'center';
    c.textBaseline='middle'; c.fillText(String(t),x,y); c.restore()
  }
  function line(a,b,color=grid,w=2,progress=1,dashed=false){
    if(progress<=0)return;
    c.save();c.strokeStyle=color;c.lineWidth=w;c.lineCap='round';
    if(dashed)c.setLineDash([8,8]);c.beginPath();c.moveTo(...a);c.lineTo(...tr(a,b,progress));c.stroke();c.restore()
  }
  function flow(a,b,u,color=sea,h=0,tip=true){
    if(u<=0)return;
    c.save();c.strokeStyle=color;c.lineWidth=3;c.lineCap='round';c.lineJoin='round';c.beginPath();
    c.moveTo(...a);for(let i=1;i<=48;i++)c.lineTo(...tr(a,b,u*i/48,h));c.stroke();
    let q=tr(a,b,u,h),v=tr(a,b,u-.01,h),angle=Math.atan2(q[1]-v[1],q[0]-v[0]);
    if(tip){for(const v of [-.55,.55])line(q,[q[0]-13*Math.cos(angle+v),q[1]-13*Math.sin(angle+v)],color,3)}
    if(u<1)dot(q,1,5,ink);c.restore()
  }
  function rect(x,y,w,h,color,opacity=.13,thick=1.8,r=12){
    c.save();c.beginPath();c.roundRect(x-w/2,y-h/2,w,h,Math.min(w/2,h/2,r));
    alpha(opacity,()=>{c.fillStyle=color;c.fill()});
    if(thick){c.strokeStyle=color;c.lineWidth=thick;c.stroke()}c.restore()
  }
  function dot([x,y],v,r=14,color=sea,halo=0){
    if(v===' '||v===null||r<=.05)return;
    if(v==='?'){txt('?',x,y+1,2.45*r,color,'m');return}
    c.save();if(halo>0){c.shadowColor=color;c.shadowBlur=18*halo}
    c.beginPath();c.arc(x,y,r,0,Math.PI*2);c.fillStyle=c.strokeStyle=color;
    if(+v===1)c.fill();else {c.lineWidth=Math.max(2,r*.195);c.stroke()}c.restore()
  }
  function heading(t){txt(t,640,78,49,ink,'m')}
  function foot(t,col=ink,y=624,size=33){txt(t,640,y,size,col)}
  function pair(t,y=621,col=corn){
    const arrow=t.includes('⇒')?'⇒':t.includes('⇔')?'⇔':'';
    if(!arrow){txt(t,640,y,39,col,'m');return}
    let parts=t.split(arrow),x=arrow==='⇔'?514:640;
    txt(parts[0].trim(),x-55,y,39,col,'mr');txt(parts[1].trim(),x+55,y,39,col,'ml');
    fixedArrow([x-29,y-3],[x+29,y-3],1,0,col);
    if(arrow==='⇔')fixedArrow([x+29,y+7],[x-29,y+7],1,0,col);
  }
  function board(name,data,x,y,d,opt={}){
    const k=data.length,L=opt.names||'ABCO',col=opt.color||(name==='R'?blue:sea),
      at=(i,j)=>[x+(j+1-k/2)*d,y+(i+1-k/2)*d],
      row=i=>[x+d/2,at(i,0)[1]],column=j=>[at(0,j)[0],y+d/2],
      cell=(i,j,h=corn,op=1)=>alpha(op,()=>rect(...at(i,j),d*.88,d*.88,h,.16,2)),
      band=(i,h=corn,op=1,v=false)=>alpha(op,()=>rect(...(v?column(i):row(i)),d*(v?.89:k-.07),d*(v?k-.07:.89),h,.115,2)),
      colband=(i,h,op)=>band(i,h,op,true);
    const [l,t]=at(-1,-1),tint=opt.tint||(()=>null);
    txt(name,l,t,.45*d,col,'mi');
    for(let i=0;i<k;i++)alpha(opt.label?opt.label(i):1,()=>{
      txt(L[i],...at(-1,i),.39*d,ink,'mi');txt(L[i],...at(i,-1),.39*d,ink,'mi')
    });
    line([l+.49*d,t-.38*d],[l+.49*d,t+(k+.39)*d],grid,2);
    line([l-.38*d,t+.49*d],[l+(k+.39)*d,t+.49*d],grid,2);
    for(let i=0;i<k;i++)for(let j=0;j<k;j++){
      const v=data[i][j],f=opt.show?opt.show(i,j):1,cc=tint(i,j)||(v==='?'?'#7084a0':v==='0'?muted:col);
      alpha(f,()=>dot(at(i,j),v,d*.163*(.55+.45*f),cc))
    }
    return {at,row,column,band,colband,cell,d,k}
  }
  function strip(data,xy,d,col=corn,label='',vertical=false,opaque=true){
    let [x,y]=xy,k=data.length,w=d*(k-.05),h=.89*d;
    if(opaque)rect(x,y,vertical?h:w,vertical?w:h,paper,1,0);
    rect(x,y,vertical?h:w,vertical?w:h,col,.105,2);
    if(label)txt(label,x-d*(k+1)/2,y,d*.43,col,'mi');
    for(let i=0;i<k;i++){const t=(i-(k-1)/2)*d;dot([x+(vertical?0:t),y+(vertical?t:0)],data[i],.163*d,col)}
  }
  function emph(B,i,j,color=corn,u=1,v=1){
    alpha(u,()=>{B.cell(i,j,color);dot(B.at(i,j),v,B.d*.17,color,.7)})
  }
  function fixedArrow(a,b,u=1,h=0,color=corn){flow(a,b,u,color,h)}
  function legend(x=640,y=625){
    dot([x-128,y],1,10,sea);txt('yes',x-76,y,26);dot([x+60,y],0,10,muted);txt('no',x+105,y,26)
  }
  function labelName(B,i,u=1,color=corn){
    alpha(u,()=>{const [x,y]=B.at(i,-1);rect(x,y,.79*B.d,.79*B.d,paper,1,0);txt('ABCO'[i],x,y,.48*B.d,color,'mi')})
  }
  c.save(); c.fillStyle=paper;c.fillRect(0,0,W,H);c.lineCap='round';c.lineJoin='round';
  // A relationship first appears as an arrow. The same fact later occupies
  // one cell of Q. The two names are labels supplied by the viewer.
  function world(){
    const intro=s===0, proof=s===7, ending=s===9;
    if(intro&&n===1){
      txt('Where do the rules of',640,270,70,ink,'m');
      txt('logic come from?',640,379,88,corn,'m');
      const u=go(.26,.9);
      line([541,505],[740,505],sea,2,u);dot([541,505],1,6,sea);
      dot([541+199*u,505],1,6,sea,.8);return
    }
    const moving=intro&&n>=8,half=moving?(n===8?go(.21,.85):1):0;
    const center=640-302*half,y=347,scale=1-.18*half;
    const nodes=[[-207,0],[207,0],[-374,-165],[-506,4],[-401,161],[-134,187],[69,137],[384,157],[515,2],[387,-160],[140,-186],[-43,-133],[-548,-137],[551,181],[-574,181],[566,-111]];
    const edges=[[2,11],[3,2],[4,3],[4,5],[5,6],[6,7],[7,8],[8,9],[9,10],[10,11],[12,2],[12,3],[12,14],[14,4],[9,15],[8,15],[13,7],[13,8],[2,4],[5,11],[9,7],[6,10],[3,0],[2,0],[0,4],[0,5],[0,11],[1,9],[8,1],[1,7],[6,1],[1,10]];
    const pts=nodes.map(([x,y])=>[640+x,347+y]);
    const reveal=intro&&n===2?go(.02,.89):1;
    const fade=intro?(n<4?1:n===4?1-.88*go(.13,.91):n===5?.12*(1-go(0,.6)):0):0;
    const spot=intro&&n===3?go(.2,.51)*(1-.65*go(.7,1)):0;
    if(fade>0)alpha(fade,()=>{
      edges.forEach(([a,b],i)=>{
        let u=clamp(1.45*reveal-.45*((i*7%edges.length)/edges.length));
        let hit=a===0||b===0;
        alpha(hit?.74+.26*spot:.57-.35*spot,()=>{
          const ab=pts[a],to=pts[b],v=(i%2?1:-1)*Math.min(32,Math.abs(ab[0]-to[0])*.09);
          const col=hit?sea:i%3===1?blue:'#6689b0';
          const arc=t=>tr(ab,to,t,v);
          for(let j=0;j<22;j++)line(arc(j*u/22),arc((j+1)*u/22),col,hit?2+spot:1.65);
          if(u>0&&u<1)dot(arc(u),1,3.6,ink,.7);
          if(hit&&spot>0)dot(arc(a===0?go(.28,.89):1-go(.28,.89)),1,6*spot,corn,1);
        })
      });
      pts.slice(2).forEach((pt,i)=>{
        let visible=clamp((reveal-.38-i*.014)*3.2);
        alpha(visible,()=>dot(pt,1,(i>9?5:9)*visible,i%3===1?blue:'#b8d8ee',.35))
      })
    });
    const named=intro?(n<4?0:n===4?go(.18,.66):1):1;
    const dist=207*scale,ax=center-dist,bx=center+dist;
    const A=[ax,y],B=[bx,y];
    if(intro){
      if(n===2||n===3)heading('A world made entirely of relationships');
      if(n===4)heading('The letters are just for us');
      if(n===5)heading('A is related to B');
      if(n===6)heading('Must B be related to A?');
      if(n===7)heading('Either answer is possible so far');
      if(n===8)heading('Can these relationships recover themselves?');
      if(n===9)heading('Could a rule for recovery force the reverse arrow?');
      if(n===10)heading('What can we afford to lose?');
    }else heading(proof?'There’s our missing arrow':'Where did the “must” come from?');
    let forward=intro?(n<=4?0:n===5?go(.46,.94):1):1;
    let backward=proof?go(.06,.32):ending?1:n===7?go(.21,.52)*(1-go(.67,.94)):0;
    function arc(a,b,v,sign,col,ghost){
      const angle=sign<0?1:-1, start=[a[0]+angle*26,y+sign*17],end=[b[0]-angle*26,y+sign*17];
      const pos=u=>tr(start,end,u,-sign*86*scale);
      if(ghost){
        for(let k=0;k<52;k+=2)line(pos(k/52),pos((k+1)/52),col,2.5)
      }else if(v>0)flow(start,end,v,col,-sign*86*scale)
    }
    if(forward>0)arc(A,B,forward,-1,sea,false);
    if((intro&&n>=6)||proof){
      let u=intro&&n===6?go(.06,.69):1;
      alpha((1-backward)*u,()=>{arc(B,A,1,1,muted,true);txt('?',center,y+149*scale,49,corn,'m')})
    }
    if(backward>0)arc(B,A,backward,1,corn,false);
    alpha(clamp(3*reveal-1.7),()=>{
      for(let i of [0,1]){
        let point=i?B:A;
        let radius=13+named*6+(i?0:spot*7);
        const tint=i?blue:sea;
        dot(point,1,radius,tint,.7);
        alpha(named,()=>txt('AB'[i],point[0]+(i?58:-58),point[1],54,ink,'mi'))
      }
    });
    if(intro&&n===3)alpha(go(.44,.74),()=>foot('What would be left if we took the relationships away?',ink,627,30));
    if(intro&&n===6)alpha(go(.49,.8),()=>foot('Is the reverse arrow inevitable?',corn));
    if(half>0)alpha(half,()=>{
      let q=board('Q',['?1','??'],937,348,105,{names:'AB'});
      const v=n===8?go(.62,.93):1;
      emph(q,0,1,sea,v);
      if(n===8&&v>0&&v<1)dot(tr([center,y-80],q.at(0,1),v,87),1,12,corn,.8);
      if(n>=9)q.cell(1,0,corn,n===9?go(.45,.82):1);
      if(n===9)alpha(go(.34,.71),()=>foot('A rule about rebuilding the table will decide this cell.',corn,618,31));
      if(n===10)alpha(go(.12,.54),()=>foot('Can we lose a name and keep every answer?',corn))
    });
    if(proof)alpha(go(.38,.79),()=>foot('The return rule forces symmetry.',sea));
    if(ending)alpha(go(.23,.7),()=>foot('In this world, exact entry return forces symmetry.',sea))
  }
  if(s===0||beat.id==='7.11'||beat.id==='9.11'){
    world();c.restore();return
  }
  if(s===1){
    heading(n===9?'What did we lose?':'Which letter did I cover up?');
    if(n<=2){
      const d=134;
      for(let j=0;j<3;j++){
        let x=690+(j-1)*d;txt('ABC'[j],x,263,48,ink,'mi');
        let u=n===1?0:ease((elapsed-[3.57,5.66,7.89][j])/.34);
        alpha(1-u,()=>txt('?',x,386,47,muted,'m'));
        alpha(u,()=>dot([x,386],Q[0][j],23*u,j===1?sea:muted,.5));
        alpha(u,()=>txt(j===1?'yes':'no',x,499,28,j===1?sea:muted))
      }
      txt('?',422,386,58,corn,'m');rect(690,386,398,112,corn,.07,2);
      if(n===1)alpha(1-go(.3,.85),()=>txt('Can a table reproduce itself?',640,620,31,sea,'m'))
    }else{
      const d=77,q=board('Q',Q,612,398,d,{show:(i,j)=>n===3?go(.05+.055*(3*i+j),.42+.055*(3*i+j)):1});
      const high=[650.5,169],A=q.row(0),C=q.row(2),r=n<5?high:n===5?tr(tr(high,A,go(0,.21)),C,go(.34,.74)):n===8?tr(C,A,go(.14,.53)):n>=9?A:C;
      if(n>=6){
        q.band(0,sea);q.band(2,sea);
        if(n<=7){let j=n===6?Math.min(2,Math.floor(p*5.99)%3):Math.min(2,Math.floor(p*3));
          q.colband(j,blue,.79);labelName(q,0,1,sea);labelName(q,2,1,sea)}
      }
      if(n<9){
        strip('010',r,d,corn);
        let lab=n>=8?'C':'?';txt(lab,r[0]-d*2-72,r[1],40,corn,'mi');
        line([r[0]-d*2-51,r[1]],[r[0]-d*2-27,r[1]],corn,2)
      }
      if(n===5)foot(p<.55?'A fits.':'C fits too.',corn);
      if(n===6)foot('Could another lookup settle it?',ink);
      if(n===7||n===8)pair('Q(A, t) = Q(C, t)   for every t');
      if(n===9)foot('The name is uncertain. Every answer is known.',sea)
    }
  }
  if(s===2){
    heading(['','One lookup','Can we recover every answer?','Exact reproduction','Would copying tell us anything?','What does the datum require?','What can Q take as input?','What can we compare?','Do these two rows agree everywhere?'][n]);
    const x=n===1?640-300*go(.69,1):340,q=board('Q',Q,x,345,93);
    if(n===1){
      line(tr(q.at(0,-1),q.at(0,1),.13),q.at(0,1),corn,3,go(.04,.34));line(tr(q.at(-1,1),q.at(0,1),.26),q.at(0,1),corn,3,go(.27,.51));
      emph(q,0,1,corn,go(.44,.63));alpha(go(.52,.8),()=>foot('One evaluation gives one answer.',corn))
    }else if(n<=4){
      const z=board('?',n===2?['???','???','???']:Q,940,345,93,{color:corn,show:(i,j)=>n===2?go(.16,.57):n===4?1:go(.2+.068*(i*3+j),.33+.068*(i*3+j))});
      fixedArrow([552,366],[729,366],n===2?go(.08,.55):1);
      if(n===3){const k=Math.min(8,Math.floor(clamp((p-.2)/.6)*9));[q,z].forEach(b=>b.cell(Math.floor(k/3),k%3))}
      if(n===4){const u=go(.04,.55);alpha(1-go(.58,.79),()=>{for(let i=0;i<3;i++)strip(Q[i],tr(q.row(i),z.row(i),u,40),93,sea)})}
      foot(n===4?'Copying would let every table pass.':n===2?'Nine questions. Nine answers.':'Each cell must come back exactly.',n===4?red:corn)
    }else if(n===5){
      emph(q,0,1,corn,go(.14,.34));
      txt('At least one yes',892,232,41,corn,'m');
      alpha(go(.31,.49),()=>txt('Two rules for getting answers back',890,343,33,ink));
      alpha(go(.45,.65),()=>txt('Entry return',890,421,31,sea));
      alpha(go(.56,.76),()=>txt('Local return',890,480,31,muted));
      alpha(go(.71,.95),()=>foot('First, let’s try a small experiment.'))
    }else if(n===6){
      const u=go(.02,.2)-go(.33,.51);
      txt('Q(',710,338,61,sea,'mi');txt(',',892,341,56,ink,'m');txt(')',1074,338,61,ink,'m');
      for(let i=0;i<2;i++){
        const x=817+i*153;line([x-29,383],[x+29,383],corn,2.5);
        alpha(1-u,()=>txt('AB'[i],x,337,59,ink,'mi'));
        alpha(u,()=>board('Q',Q,x,324-40*u,32))
      }
      q.band(0,corn,go(.7,.91));foot(p<.52?'Q takes two names.':'Each name gives us a row.',corn)
    }else{
      q.band(0,corn);q.band(2,corn);
      for(const i of [0,2]){const u=n===7?go(.1+i*.11,.6+i*.11):1;strip(Q[i],tr(q.row(i),[930,266+86*i],u),93,corn,u===1?'AC'[i/2]:'')}
      if(n===8)for(let j=0;j<3;j++){const x=930+93*(j-1);alpha(go(j*.24,.26+j*.24),()=>txt('=',x,352,39,sea,'m'))}
    }
  }
  if(s===3){
    heading(n<5?'Which rows agree everywhere?':'Have we seen this pattern before?');
    const q=board('Q',Q,332,345,96),r=board('R',R,948,345,96,{show:(i,j)=>{
      if(i===0)return n>j+1?1:n===j+1?(n===1?go(.88,.96):go(.69,.93)):0;
      return n>5?1:n===5?go((3*i+j-3)*.064,.23+(3*i+j-3)*.064):0
    }});
    if(n<=3){
      let j=n-1;q.band(0,corn,n===1?go(.41,.62):1);q.band(j,n===2?red:corn,n===1?go(.52,.72):1);
      if(n===2){q.cell(0,0,red,go(.34,.62));q.cell(1,0,red,go(.34,.62))}
      alpha(n===1?go(.46,.7):1,()=>{r.cell(0,j,corn);txt('A  ?  '+'ABC'[j],640,318,35,ink,'mi')});
      alpha(n===1?go(.88,.96):go(.7,.9),()=>txt(j===1?'no':'yes',640,385,35,j===1?red:sea));
      foot('A filled circle in R means the two rows of Q agree.',muted,619,30)
    }else if(n===4){
      r.band(0,corn);for(let j=0;j<3;j++)alpha(ease((elapsed-[3,4,4.94][j])/.35),()=>txt(j===1?'no':'yes',r.at(0,j)[0],558,28,corn))
    }else{
      const mid=[640,545],u=n===5?go(.34,.95):1,v=n===6?go(.32,.85):n>=7?1:0;
      r.band(0,corn);strip('101',tr(tr(r.row(0),mid,u),q.row(1),v),96,corn);
      labelName(q,1,v);if(n===7)pair('R(A, –) = Q(B, –)')
    }
  }
  if(s===4){
    heading(n<=4?'Bring the matching name back to R':n<=7?'Does the choice of name matter?':n===8?'Every cell came back':'What counts as a yes?');
    const d=77,q=board('Q',Q,323,300,d),r=board('R',R,957,300,d);
    function out(i,u=1){alpha(u,()=>{txt('ABC'[i],535,498+55*i,29,ink,'mi');strip(Q[i],[645,498+55*i],54,sea)})}
    function carry(i,j,u){
      r.band(i,corn);strip(R[i],tr(r.row(i),q.row(j),u,52),d,corn);labelName(q,j,u)
    }
    if(n<=4){
      carry(0,1,n===1?0:n===2?go(.12,.46):1);
      if(n>=2){
        const u=n===2?go(.51,.88):1;
        if(u>0&&u<1){
          const at=tr(q.at(1,-1),r.at(1,-1),u,116);
          rect(...at,57,61,paper,1,0,24);txt('B',...at,46,corn,'mi')
        }
        labelName(r,1,u);r.band(1,sea,u)
      }
      if(n===1)foot('Start with the first row of R.',corn);
      if(n===2)foot('Take the name B back to R.',sea);
      if(n===3)for(let j=0;j<3;j++){let u=ease((elapsed-[0,.91,1.92][j])/.31);
        alpha(u,()=>{r.cell(1,j,sea);dot([565+75*j,555],Q[0][j],14,sea)})}
      if(n===4){out(0);q.band(0,sea,go(.13,.5));foot('The returned row agrees with A in Q.',sea,619,32)}
    }else if(n<=8){
      out(0);r.band(1,corn,n===8?0:1);
      if(n===5)foot('Which name would you bring back?',corn);
      if(n===6||n===7){
        for(let i of [0,2]){
          let u=n===6?go(i*.14,.22+i*.14):1;
          alpha(u,()=>carry(1,i,u));if(n===7){r.band(i,sea,go(.33,.64));labelName(r,i,go(.33,.64),sea)}
        }
        if(n===6)foot('A or C?',corn);
        if(n===7){out(1,go(.59,.83));foot('Both give the very same answers.',sea,648,29)}
      }
      if(n===8){
        out(1);out(2,go(.01,.28));r.band(2,corn,go(.06,.29));
        alpha(go(.18,.46),()=>txt('Returned',640,440,25,sea));
        for(let i=0;i<3;i++){
          let u=go(.08+.126*i,.65+.126*i);
          if(u>0)strip(Q[i],tr([645,498+55*i],q.row(i),u,32),mix(54,d,u),sea)
        }
      }
    }else{
      q.band(1,corn);r.band(0,corn);labelName(q,1);labelName(r,1);
      if(n===9){r.cell(1,1,sea,go(.65,.89));foot('Is there a match in Q that says yes in R?',corn,559,35)}
      else {
        const a=n===10?go(0,.31):1,b=n===10?go(.46,.83):1;
        alpha(a,()=>{dot([377,538],1,14,sea);txt('A match says yes',425,538,32,sea,'l')});
        alpha(b,()=>{dot([377,607],0,14,n===11?corn:muted);txt('Otherwise',425,607,32,n===11?corn:muted,'l')});
        if(n===11)line([425,633],[580,633],corn,3,go(.29,.82))
      }
    }
  }
  function stories(k){
    const a=k>=13?1:0,b=k>=14?1:0;
    for(let i of [0,1]){
      const x=395+i*490;
      txt(i?'Q′(O, A)':'Q′(A, A)',x,208,42,ink,'mi');
      alpha(i?b:a,()=>{
        txt(i?'No matching name':'B answers no',x,306,34,i?red:sea);
        if(!i)txt('B',x,384,48,sea,'mi');
        line([x-47,425],[x+47,425],i?red:sea,2.5,1,!!i);
      });
      dot([x,507],0,28,corn)
    }
    if(k>=15)txt('=',640,507,54,corn,'m')
  }
  if(s===5){
    if(n<=11){
      heading(n===1?'Give O an empty row and column':n<=4?'Does a blank row agree with itself?':n<=6?'Who could match this row?':n<=8?'What comes back for O?':n<=10?'Do the old matches survive?':'All sixteen answers came back');
      let q=board('Q',Q4,334,333,76,{show:(i,j)=>n===1&&(i===3||j===3)?go(.05,.57):1,label:i=>n===1&&i===3?go(.04,.35):1}),
        r=board(n===11?'Q′':'R',n===11?Q4:R4,946,333,76,{color:n===11?sea:blue,show:(i,j)=>{
          if(i===3&&j===3&&n<4)return n===3?go(.57,.87):0;
          return n===1&&(i===3||j===3)?go(.49,.84):1
        }});
      if(n<=4){
        q.band(3,corn,n===1?go(.13,.51):1);
        if(n===1){q.colband(3,corn,go(.35,.73));legend()}
        else {r.cell(3,3,corn);alpha(n===2?1:1-go(.43,.63),()=>txt('?',...r.at(3,3),32,corn,'m'));
          if(n===3)emph(r,3,3,corn,go(.57,.87));
          if(n===4){r.band(3,corn);foot('Only O has a completely blank row.',corn)}
        }
      }else if(n<=6){
        const u=n===5?go(.07,.7):1,st=n===5?0:go(.03,.73)*3, j=Math.round(st);
        r.band(3,corn);q.colband(3,red,u);
        let target=[q.row(0)[0]+54,q.row(0)[1]+st*q.d];
        if(n===5&&u<1)strip('0001',tr(r.row(3),target,u,72),q.d,corn);
        else {
          q.cell(j,3,red);
          dot([target[0]+q.d*1.5,target[1]],1,11,corn,.7);
          if(n===6)alpha(go(.5,.8),()=>txt('≠',608,353,47,red,'m'))
        }
        foot(n===5?'The pattern ends in a yes.':'Nobody says yes in the last column of Q.',n===5?corn:red)
      }else if(n<=8){
        r.band(3,corn);q.colband(3,red);
        txt('O',479,602,36,ink,'mi');
        for(let j=0;j<4;j++){
          const u=n===7?0:ease((elapsed-[3.45,5.48,7.57,9.59][j])/.34),x=555+j*73;
          txt('ABCO'[j],x,554,25,muted,'mi');
          alpha(1-u,()=>txt('?',x,602,31,muted,'m'));alpha(u,()=>dot([x,602],0,14,corn));
        }
        if(n===8)q.band(3,corn,go(.76,.98))
      }else if(n<=10){
        for(let i=0;i<3;i++){
          const j=[1,0,1][i],u=n===9?0:go(.04+i*.23,.43+i*.23);
          r.band(i,i===1?sea:corn);if(u>0)strip(R4[i],tr(r.row(i),q.row(j),u,46),q.d,i===1?sea:corn)
        }
        if(n===10){q.colband(3,sea,go(.44,.88));r.colband(3,sea,go(.44,.88))}
        foot(n===9?'Three old rows, each one place longer.':'Both sides gained the same final no.',sea)
      }else{
        for(let i=0;i<4;i++)for(const B of [q,r])B.band(i,sea,go(.08*i,.48+.08*i));
        const f=ease((elapsed-.12)/1.36);
        if(f>0&&f<1)for(let i=0;i<4;i++)strip(Q4[i],tr(r.row(i),q.row(i),f),76,sea);
        alpha(f,()=>txt('=',640,365,69,sea,'m'));
        txt('Original',334,595,31,muted);txt('Returned',946,595,31,muted)
      }
    }else{
      heading(n===16?'Could an empty search give us a yes?':'Two ways to get a no');stories(n);
      if(n===15)foot('The final table can’t tell them apart.',corn);
      if(n===16)alpha(go(.5,.82),()=>{txt('?',885,384,44,red,'m');dot([640,625],1,17,sea,1)})
    }
  }
  // This bridge shows only access to the same pair. It is not an entry in Q.
  function bridge(a,b,y,u=1,v=1,mid='(d, O)',ox=886){
    const x=ox-202,z=ox+202;
    txt('(x, '+a+')',x,y,38,ink,'mi');
    line([x+62,y],[ox-68,y],blue,3,u,true);
    alpha(u,()=>txt(mid,ox,y,38,blue,'mi'));
    if(b){line([ox+68,y],[z-62,y],blue,3,v,true);alpha(v,()=>txt('(x, '+b+')',z,y,38,ink,'mi'))}
  }
  function unknown(data,opt={}){
    return board('Q',data,304,346,92,opt)
  }
  function turn(B,i,j,u,color=corn){
    let a=B.at(i,j),b=B.at(j,i);
    line([B.at(0,0)[0]-37,B.at(0,0)[1]-37],[B.at(2,2)[0]+37,B.at(2,2)[1]+37],grid,1.8,1,true);
    alpha(u,()=>{rect(...b,59,62,paper,1,0);B.cell(j,i,color)});
    let pos=tr(a,b,u,-28);dot(pos,1,16,color,1);
  }
  if(s===6){
    heading(['','A yes needs a witness','Start with one known yes','How does the datum return an entry?','Keep the reference x fixed','When do two pairs agree?','One pair can serve two names','What would return Q(A, B)?','Can the same C pass both tests?','One success is enough','Exact return works both ways'][n]);
    if(n===1){
      let u=go(.06,.44);dot([640,302],1,47,sea,.8);
      alpha(u,()=>{line([640,377],[640,433],sea,3,u,true);txt('Who said yes?',640,506,45,ink,'m')})
    }else{
      const q=unknown(['?1?','???','???']);emph(q,0,1,corn);
      if(n===2){
        txt('A says yes to B.',882,279,45,corn,'m');
        alpha(go(.45,.74),()=>txt('How do we get this yes back?',882,396,34));
        foot('A question mark means we don’t know yet.',muted,610,30)
      }else if(n===3){
        txt('A matching row',884,240,40,muted,'m');
        fixedArrow([884,297],[884,361],go(.29,.54),0,blue);
        alpha(go(.53,.88),()=>txt('A shared pair',884,423,44,blue,'m'));
        foot('The experiment used rows. The first rule uses pairs.',ink,618,31)
      }else if(n===4){
        txt('(x, A)',885,335,77,ink,'mi');
        alpha(go(.1,.48),()=>{line([824,392],[869,392],corn,3);txt('reference',844,444,27,corn)});
        foot('The rule must work for every choice of x.',muted)
      }else if(n===5){
        txt('ActiveLink',888,212,49,blue,'m');bridge('A','',331,go(.18,.53),0,'(d, O)',979);
        alpha(go(.34,.65),()=>txt('Same answers to every allowed test',888,457,30));
        alpha(go(.69,.95),()=>{fixedArrow([859,372],[900,372],1,0,blue);fixedArrow([900,390],[859,390],1,0,blue);foot('Agreement goes both ways.',blue)})
      }else if(n===6){
        bridge('A','C',283,go(.08,.32),go(.53,.79));
        alpha(go(.34,.49),()=>{txt('O has a blank row.',886,397,32,muted);
          for(let i=0;i<4;i++)dot([815+i*47,463],0,9,muted)});
        alpha(go(.81,.98),()=>foot('A and C share the pair (d, O).',blue))
      }else{
        let a=n===7?go(.1,.5):1,v=n===7?0:n===8?go(.43,.77):1;
        alpha(a,()=>{txt('A and C share a pair.',886,204,33,blue);bridge('A','C',294)});
        alpha(n===7?go(.52,.84):1,()=>{txt('Does B say yes to C?',886,414,35,corn);q.cell(1,2,corn,v)});
        if(n===7)foot('Look for one pair and one name C.',muted);
        if(n===8)foot('Both checks must use the same C.',sea);
        if(n===9)foot(p<.62?'No means every choice fails.':'We’re allowed to use C = A.',corn);
        if(n===10){
          txt('Original yes',420,611,32,sea);txt('Returned yes',866,611,32,sea);
          fixedArrow([551,600],[728,600],go(.17,.49),0,sea);
          fixedArrow([728,622],[551,622],go(.56,.91),0,sea)
        }
      }
    }
  }
  if(s===7){
    heading(n===1?'One yes forces another':n<=3?'B now has a yes of its own':n<=6?'Who can return the mirror cell?':n<=8?'B can be its own witness':n===9?'The mirror cell has to be yes':'What if the table is infinite?');
    const known=n>1||p>.67, q=unknown(['?1?',known?'??1':'???','???']);
    emph(q,0,1,corn);if(known)emph(q,1,2,sea,n>1?1:go(.67,.85));
    if(n<4){
      bridge('A','C',232,1,n===1?go(.08,.48):1);
      if(n===1){
        alpha(go(.48,.77),()=>txt('B says yes to C.',888,392,43,sea,'m'));
        foot('C could be a name we already know.',muted)
      }else{
        let u=n===2?go(.51,.88):1;
        alpha(u,()=>bridge('B','',409,1,0,'(d′, O′)'));
        alpha(n===2?go(.78,.98):1,()=>txt('B has access to a pair.',884,511,31,blue));
        foot(n===2?'Use the return rule once more.':'We have everything we need.',sea)
      }
    }else if(n<10){
      const z=n>=7?'B':'?',u=n===7?go(.03,.72):1;
      if(n<9)q.cell(1,0,corn);
      bridge('B',z,256,1,u,'(d′, O′)');
      txt('B shares a pair with '+z+(z==='?'?'':'.'),886,358,33,blue);
      if(n>=5)alpha(n===5?go(.39,.74):1,()=>txt('A says yes to '+z+(z==='?'?'':'.'),886,445,33,corn));
      if(n===4)foot('Does B say yes to A?',corn);
      if(n===5||n===6)foot('The same name must fill both places.',muted);
      if(n===7||n===8){
        alpha(u,()=>{line([673,309],[673,285],sea,3);line([1076,309],[1076,285],sea,3)});
        if(n===8)emph(q,0,1,corn,.55+.45*pulse(.4,.95));
        foot(n===7?'B itself.':'A already says yes to B.',corn)
      }
      if(n===9){turn(q,0,1,go(.14,.58));alpha(go(.52,.78),()=>pair('Q(A, B)   ⇒   Q(B, A)'))}
    }else{
      turn(q,0,1,1);let u=go(.16,.78);
      for(let i=0;i<3;i++){
        alpha(u,()=>{txt('…',548,q.at(i,0)[1],33,muted);for(let a of [-10,0,10])dot([q.at(0,i)[0],563+a],1,2.8,muted)})}
      txt('A says yes to B.',895,225,38,corn,'m');
      txt('B has a yes, so B has a pair.',895,339,36,blue,'m');
      txt('B says yes to A.',895,453,38,corn,'m');
      alpha(go(.46,.86),()=>foot('The proof never counts the names.',sea,643))
    }
  }
  if(s===8){
    heading(n<=2?'Can A and C disagree anywhere?':n<=6?'Try any column t':n===7?'Now exchange A and C':'One pair settles the whole row');
    if(n<=7){
      // A, t, C are roles. The proof never assumes they are distinct.
      const a=n>=3&&(n!==3||p>.23),ta=n>=4,ct=n>=7;
      const q=unknown([a?'?1?':'???',ta?'1??':'???',ct?'?1?':'???'],{names:'AtC'});
      bridge(n===7?'A':'C',n===7?'C':'A',253);
      q.band(0,blue,n<=2?1:.23);q.band(2,blue,n<=2?1:.23);
      if(n<=2){txt('One shared pair',885,370,39,blue,'m');
        if(n===2){q.colband(1,corn,go(.08,.63));foot('Choose a column after fixing the pair.',corn)}
      }else if(n<=6){
        if(a)emph(q,0,1,corn,n===3?go(.21,.36):1);
        if(n===3&&p>.45)turn(q,0,1,go(.49,.89));
        if(n>=4)emph(q,1,0,corn);
        if(n>=4)q.cell(2,1,sea);
        if(n===3){txt('A says yes to t.',886,393,35,corn);
          alpha(go(.48,.91),()=>txt('So t says yes to A.',886,466,35,corn))}
        if(n===4)txt('Does C say yes to t?',886,403,38,sea,'m');
        if(n===5){txt('Who shares a pair with C?',886,384,32,blue);alpha(go(.4,.72),()=>txt('Whom does t say yes to?',886,464,32,corn))}
        if(n===6){
          fixedArrow([695,320],[1072,320],go(.02,.39),-26,blue);
          txt('A does both jobs.',886,439,37,ink,'m');
          let u=go(.41,.83);alpha(u,()=>{rect(...q.at(2,1),59,61,paper,1,0);emph(q,2,1,sea)});
          alpha(u,()=>pair('Q(A, t)   ⇒   Q(C, t)',618,sea))
        }
      }else{
        emph(q,2,1,sea);
        const u=go(.22,.64);turn(q,2,1,u,sea);
        txt('C says yes to t.',886,385,34,sea);alpha(u,()=>txt('So t says yes to C.',886,457,34,sea));
        emph(q,0,1,corn,go(.65,.93));alpha(go(.55,.89),()=>pair('Q(C, t)   ⇒   Q(A, t)'))
      }
    }else{
      const u=n===8?go(.01,.95):1,sel=6*u;
      txt('t',370+90*sel,191,45,corn,'mi');
      for(let i=0;i<2;i++){
        let y=283+i*(135-(n===9?go(.05,.83):n===10?1:0)*19);
        txt('AC'[i],251,y,47,i?sea:corn,'mi');
        for(let j=0;j<7;j++)txt('?',370+90*j,y,36,muted,'m');
        rect(640,y,626,76,i?sea:corn,.07,1.7)
      }
      const h=n===8?135:n===9?135-19*go(.05,.83):116;
      rect(370+90*sel,283+h/2,72,h+79,blue,.12,2);
      if(n>=9)for(let j=0;j<7;j++)alpha(n===9?go(.02+.07*j,.42+.07*j):1,()=>{
        txt('=',370+90*j,283+h/2,32,ink,'m')
      });
      pair('Q(A, t)   ⇔   Q(C, t)     for every t',535,sea);
      if(n===10)foot('Even one disagreement would rule out a shared pair.',ink,624,30)
    }
  }
  if(s===9){
    if(n<=9){
      heading(n===1?'Could we match a column instead?':n===2?'Which column in Q is the same?':n===3?'What should a reader preserve?':n<=5?'Follow the copied question':n===6?'Where do the two strips cross?':n===7?'The two routes meet at the mirror cell':n===8?'What does “same views” give us?':'What fixes the answers of ReadThrough?');
      const l=board('R',R,227,310,80),q=board('Q',Q,640,310,80),r=board('R',R,1053,310,80);
      if(n===1){emph(q,0,1,corn);foot('Recover Q(A, B).',corn)}
      if(n>=2&&n<=7){
        const u=n===2?go(.57,.9):1;
        r.colband(1,sea);strip('010',tr(r.column(1),q.column(0),u,51),80,sea,'',true);
        if(n===2){
          for(let i=0;i<3;i++)alpha(go(.29+.12*i,.345+.12*i),()=>r.cell(i,1,sea));
          alpha(u,()=>pair('R(–, B) = Q(–, A)',603,sea))
        }
        if(n===3){
          alpha(go(.13,.44),()=>{l.band(0,corn);foot('At Q, give back the starting row.',corn,555,31)});
          alpha(go(.5,.91),()=>foot('A copied question keeps its answer.',sea,619,31))
        }
        if(n===4||n===5){
          l.band(0,corn);const v=n===4?go(.62,.92):1;
          alpha(v,()=>l.colband(0,sea));if(n===5)emph(l,0,0,corn);
          foot(n===4?'Read row A at column A on the left.':'R(A, A) is yes.',corn)
        }
        if(n===6||n===7){
          l.band(0,corn);let u=n===6?go(.06,.4):1;
          strip('101',tr(l.row(0),q.row(1),u,36),80,corn);
          if(n===6){emph(r,1,1,corn,go(.1,.3));emph(l,0,0,sea,go(.39,.67));
            foot('Row B on the right. Column A on the left.',ink)}
          if(n===7){
            const v=go(.05,.46);[l,q,r].forEach((b,i)=>emph(b,i?1:0,i===2?1:0,corn,v));
            q.cell(0,1,sea,go(.27,.69));alpha(go(.35,.78),()=>pair('R(A, A)   =   Q(B, A)   =   R(B, B)',591))
          }
        }
      }
      if(n===8){
        const i=Math.min(2,Math.floor(clamp((p-.1)/.77)*3)),j=i===1?0:1;
        l.band(i,corn);q.band(j,corn);r.colband(j,sea);q.colband(i,sea);
        foot('Every row on the left and every column on the right',ink,552,30);
        foot('has a match in Q.',ink,603,30)
      }
      if(n===9){
        l.band(0,corn);q.band(1,corn);q.colband(0,sea);r.colband(1,sea);emph(q,1,0);
        foot('Return the starting row at Q. Respect copied columns.',ink,557,31);
        alpha(go(.42,.87),()=>foot('On tables with the same views, every answer is fixed.',sea,624,30))
      }
    }else if(n===10){
      heading('A missing name and a missing match');stories(15);
      alpha(go(.47,.85),()=>foot('The answers alone can hide the difference.',corn))
    }else if(n===12){
      heading('What did the rule force?');bridge('A','C',224,1,1,'(d, O)',640);
      fixedArrow([640,295],[640,365],go(.08,.34),0,corn);
      alpha(go(.22,.51),()=>pair('Q(A, t)   ⇔   Q(C, t)     for every t',447,sea));
      alpha(go(.57,.9),()=>foot('The rule already asked for a pair with a blank.',muted))
    }else{
      bridge('A','C',215,1,1,'(d, O)',640);
      line([651,254],[687,254],corn,3,go(.08,.5));
      txt('Why should reproduction have to pass',640,380,51,ink,'m');
      txt('through a pair with a blank in the first place?',640,459,51,corn,'m');
      alpha(go(.61,.96),()=>txt('An open question',640,601,28,muted))
    }
  }
  c.restore();
} // end
