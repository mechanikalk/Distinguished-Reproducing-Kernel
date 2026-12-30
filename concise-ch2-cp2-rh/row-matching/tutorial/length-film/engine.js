// Diagram board. All motions and contact patterns are calculated in this file.
function draw(c,beat,elapsed,k) {
  const W=1280,H=720,t=elapsed,d=beat.duration,p=t/d;
  const paper='#0a1121',dark='#111f34',ink='#faf6e9',dim='#b0bfd7',edge='#405472',faint='#243750',
    mint='#57edd0',honey='#ffcf70',lav='#bcb0ff',pink='#ff9986',sea='#7ccaff';
  const clamp=u=>Math.max(0,Math.min(1,u)),smooth=u=>(u=clamp(u),u*u*(3-2*u)),
    go=(a,b=a+.05)=>smooth((p-a)/(b-a)),mix=(a,b,u)=>a+(b-a)*u,pi=Math.PI;
  function layer(op,f){if(op<=0)return;c.save();c.globalAlpha*=clamp(op);f();c.restore()}
  function txt(s,x,y,sz=32,col=ink,style='',bound=1230){
    c.save();c.textAlign=style.includes('l')?'left':style.includes('r')?'right':'center';c.textBaseline='middle';
    const face=style.includes('m')?'Georgia, serif':'"Avenir Next", "Helvetica Neue", sans-serif';
    c.fillStyle=col;c.font=(style.includes('i')?'italic ':'')+(style.includes('b')?'600 ':'400 ')+sz+'px '+face;
    const w=c.measureText(String(s)).width;
    if(w>bound){c.translate(x,y);c.scale(bound/w,bound/w);x=0;y=0}
    c.fillText(String(s),x,y);c.restore()
  }
  function lin(x,y,X,Y,col=edge,w=2,u=1,dash=false){
    if(u<=0)return;c.save();c.beginPath();c.lineCap='round';c.moveTo(x,y);c.lineTo(mix(x,X,u),mix(y,Y,u));
    c.lineWidth=w;c.strokeStyle=col;if(dash)c.setLineDash([6,8]);c.stroke();c.restore()
  }
  function arrow(x,y,X,Y,col=mint,u=1,w=3){
    if(u<=.02)return;lin(x,y,X,Y,col,w,u);const a=Math.atan2(Y-y,X-x),qx=mix(x,X,u),qy=mix(y,Y,u);
    for(const z of [a-.55,a+.55])lin(qx,qy,qx-13*Math.cos(z),qy-13*Math.sin(z),col,w);
  }
  function circ(x,y,r,col=ink,fill=false,w=2,part=1,ang=-pi/2){
    if(r<=0||part<=0)return;c.save();c.beginPath();if(part>=1){c.arc(x,y,r,0,pi);c.arc(x,y,r,pi,2*pi);c.closePath()}else c.arc(x,y,r,ang,ang+part*2*pi);
    c.lineWidth=w;c.strokeStyle=c.fillStyle=col;c.lineCap='round';if(fill)c.fill();else c.stroke();c.restore()
  }
  function glow(x,y,r,col,op=.2){
    layer(op,()=>{let a=c.createRadialGradient(x,y,0,x,y,r);a.addColorStop(0,col);a.addColorStop(1,col+'00');
      c.fillStyle=a;c.fillRect(x-r,y-r,2*r,2*r)})
  }
  function dot(x,y,v,r=13,col=mint,light=1){
    if(v){glow(x,y,r*3.5,col,.19*light);circ(x,y,r,col,true)}
    else circ(x,y,r*.81,col===mint?'#788fae':col,false,2.5)
  }
  function frame(x,y,w,h,col=honey,op=.085){
    c.save();c.beginPath();c.roundRect(x-w/2,y-h/2,w,h,Math.min(13,h/3,w/3));c.lineWidth=1.8;
    c.fillStyle=c.strokeStyle=col;layer(op,()=>c.fill());layer(.86,()=>c.stroke());c.restore()
  }
  function circlePoint(x,y,key,col=honey,dy=-33,dx=0,sz=29){
    circ(x,y,10,paper,true);dot(x,y,true,7.7,col);txt(key,x+dx,y+dy,sz,col,'mi')
  }
  function flight(x,y,X,Y,u,col=mint,bulge=-45,r=12){
    let a=mix(x,X,u),b=mix(y,Y,u)+bulge*Math.sin(pi*u);
    if(u===0)return;
    for(let i=1;i<30;i++){
      const v=u*i/30,j=u*(i-1)/30;
      layer(.6*i/30,()=>lin(mix(x,X,j),mix(y,Y,j)+bulge*Math.sin(pi*j),mix(x,X,v),mix(y,Y,v)+bulge*Math.sin(pi*v),col,3))
    }
    glow(a,b,42,col,.25);dot(a,b,1,r,col);
  }
  const letters=['O','P','A','E','B','4E'],vals=[0,.25,.5,1,2,4];
  const colorFor=n=>({O:lav,A:honey,E:mint,B:sea,P:pink,C:lav,'4E':dim,G:mint,X:honey}[n]||ink);
  function grid(cx,cy,names,s=66,opt={}){
    const n=names.length,x=cx-(n-1)*s/2,y=cy-(n-1)*s/2;
    const val=names.map(a=>vals[letters.indexOf(a)]),mul=opt.mul||1;
    function loc(i,j){return [x+s*j,y+s*i]}
    for(let i=0;i<n;i++){
      txt(names[i],x+s*i,y-s*.88,s*.405,colorFor(names[i]),'mi');
      txt(names[i],x-s*.88,y+s*i,s*.405,colorFor(names[i]),'mi');
    }
    lin(x-s*.55,y-s*.53,x+s*(n-.45),y-s*.53,edge,1.3);
    lin(x-s*.53,y-s*.55,x-s*.53,y+s*(n-.45),edge,1.3);
    for(const [i,j,col,op=1] of opt.mark||[])layer(op,()=>frame(x+s*j,y+s*i,s*.84,s*.84,col,.14));
    for(const [i,col,op=1] of opt.bands||[])layer(op,()=>frame(cx,y+s*i,(n-.04)*s,s*.84,col));
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      const yes=val[i]*val[j]*mul===1;
      layer(opt.fade?opt.fade(i,j):1,()=>dot(...loc(i,j),yes,s*.174,yes?mint:'#8096b4',.7));
    }
    return loc
  }
  function title(a,b,col=honey){
    txt(a,640,76,51,ink,'m','1120');if(b)txt(b,640,140,27,col,'',1100)
  }
  function ring(x,y,R,op=1){
    layer(op,()=>{circ(x,y,R,'#102b3b',true);circ(x,y,R,'#408296',false,2.3);
      for(let i=0;i<64;i++){const angle=pi*i/32,dx=Math.cos(angle),dy=Math.sin(angle);
        lin(x+(R+5)*dx,y+(R+5)*dy,x+(R+(i%8===0?16:9))*dx,y+(R+(i%8===0?16:9))*dy,edge,1.5)}
    })
  }
  const small=['O','A','E','B'];
  c.save();c.setTransform(1,0,0,1,0,0);
  c.fillStyle=paper;c.fillRect(0,0,c.canvas.width,c.canvas.height);c.restore();
  c.save();
  glow(890,310,750,'#173255',.28);glow(235,630,530,'#173c50',.16);
  if(k===0){
    const m=go(.65,.75);
    layer(1-m,()=>{
      const x=846,y=341,R=226;
      ring(x,y,R,1-go(.53,.62));
      layer(1-go(.66,.735),()=>{
        lin(x-R-26,y,x+R+44,y,dim,2);
        for(let j=0;j<=16;j++){const a=x+j*R/16;lin(a,y,a,y+(j%8===0?16:7),dim,2)}
        circlePoint(x,y,'O',lav,42);circlePoint(x+R,y,'E',mint,42);
        const f=go(.235,.35);lin(x,y,x+R/2,y,honey,5,f);
        layer(f,()=>circlePoint(x+R*f/2,y,'A',honey,-38,0,36))
      })
    });
    layer(1-go(.69,.735),()=>{
      txt('The length',90,260,75,ink,'ml',495);txt('of a yes',90,346,76,mint,'mi'+'l',500);
      layer(go(.10,.20),()=>{lin(96,420,360,420,edge,2);txt('Can a table measure?',92,470,31,dim,'l')});
    });
    layer(go(.735,.78),()=>{
      txt('All that remains',92,291,50,ink,'ml');txt('is the table.',92,361,54,mint,'mil');
      layer(go(.81,.9),()=>{
        txt('O = 0      A = ½      E = 1      B = 2',94,467,28,dim,'ml');
        txt('On this line a product of 1 gives a yes.',94,526,25,ink,'l')
      });
      grid(885,360,small,96)
    });
  }else if(k===1){
    const self=go(.24,.36),a=go(.46,.53),b=go(.61,.7),rows=go(.73,.82);
    grid(886,366,small,96,{mark:[[0,0,lav,a*(1-rows)],[1,1,honey,b*(1-rows)]],bands:[[0,lav,rows],[1,honey,rows]],
      fade:(i,j)=> i===j?1:1-self*.81+rows*(i<2?.81:0)});
    layer(1-self,()=>{
      dot(148,298,1,19);txt('Yes',202,298,44,ink,'ml');dot(148,402,0,19);txt('No',202,402,44,ink,'ml')
    });
    layer(self,()=>{
      txt('Two identical answers',80,176,43,ink,'ml',502);
      for(const [idx,who,col,tau] of [[0,'O',lav,a],[1,'A',honey,b]])layer(tau,()=>{
        const y=292+102*idx;txt('Q('+who+', '+who+')',96,y,43,col,'ml');dot(367,y,false,15);txt('No',418,y,33,ink,'l')
      });
      layer(rows,()=>{txt('Only O has a blank row.',88,520,31,lav,'l');circ(1030,318,29,honey,false,2,go(.79,.94))})
    });
  }else if(k===2){
    title('Can we move a yes onto the diagonal?');
    const x=329,y=379,s=75,z=953,u=go(.27,.55);
    const v=grid(x,y,small,s,{bands:[[2,mint,go(.22,.32)]]});
    layer(go(.17,.30),()=>{
      const m=grid(z,y,small,s,{mul:2,mark:[[1,2,honey,go(.50,.60)]],fade:(i,j)=>i===1?go(.54,.57):go(.59,.73)});
      layer(1-go(.55,.62),()=>{for(let j=0;j<4;j++){
        const [lx,ly]=v(2,j),[rx,ry]=m(1,j);
        dot(mix(lx,rx,u),mix(ly,ry,u)-60*Math.sin(pi*u),j===2,13,j===2?mint:'#819bbb')
      }});
      arrow(535,377,698,377,dim,go(.28,.4));
      layer(go(.66,.76),()=>frame(z+s*.5,y,s*.86,4*s,lav))
    });
    txt('Part of the original',295,161,27,dim,'b');layer(go(.17,.3),()=>txt('Part of a new table',918,161,27,honey,'b'));
    layer(go(.65,.72),()=>txt('Keep the same set of whole rows and columns in each direction.',640,613,30,ink,'',1170));
  }else if(k===3||k===4){
    const four=k===4, startX=158,y=317,sz=120,step=four?2:p<.235?0:p<.77?1:2;
    title(four?'Where is the number?':'Keep the question fixed',four?'':'Does A say yes to itself?');
    const names=['A','E','B'],u=go(.195,.26)+2*go(.71,.8);
    if(!four){
      lin(startX-48,y,startX+3*sz+48,y,edge,3);
      for(let i=0;i<3;i++){
        const x=startX+sz*(2**i-1);
        circlePoint(x,y,names[i],colorFor(names[i]),-44,0,36);txt(['½','1','2'][i],x,y+53,31,dim,'m');
      }
      circ(startX+sz*u,y,21,honey,false,3);
      txt(['Original','Double','Quadruple'][step],335,457,35,honey,'b');
      const br=names[step];txt('Q('+br+', A)',303,544,42,ink,'m');dot(447,542,step===2,16);
      grid(925,393,small,86,{mul:2**step,mark:[[1,1,honey]],fade:(i,j)=>i===1||j===1?1:.43});
      if(step===2)layer(go(.77,.86),()=>txt('Yes',883,600,34,mint,'b'));
    }else{
      let r=go(.15,.34),hit=go(.68,.81);
      grid(890,384,letters,66,{mul:4,mark:[[2,2,honey],[3,1,pink,hit]],bands:[[3,mint,r*.85]],fade:(i,j)=>i===2||i===3?1:.42});
      txt('Quadruple',92,210,29,honey,'bl');
      txt('Read along row E.',92,264,27,dim,'l');
      layer(r,()=>{txt('E borrows the row of 4E',92,330,35,ink,'ml',496);
        lin(94,364,534,364,edge,2);txt(hit>.5?'Q(4E, P)':'Q(4E,  ? )',260,425,42,dim,'m')});
      layer(hit,()=>{txt('P',158,533,63,pink,'mi');txt('=   ¼ E',295,533,57,ink,'m')});
    }
  }else if(k===5){
    title('What makes these two answers agree?');
    const reveal=go(.21,.35),theorem=go(.48,.59);
    grid(347,408,letters,65,{mul:4,mark:[[2,2,honey,go(.05,.14)],[3,1,pink,reveal]],fade:(i,j)=>i===2&&j===2||i===3&&j===1?1:.44});
    layer(go(.04,.12),()=>{txt('(A, A)',815,216,50,honey,'m');dot(1016,216,1,17)});
    layer(reveal,()=>{txt('(E, P)',815,306,50,pink,'m');dot(1016,306,1,17)});
    layer(theorem,()=>{
      lin(690,382,1120,382,edge,2);
      txt('A theorem from the returns',905,434,26,dim,'b');
      txt('One shared yes',905,505,41,ink,'m');
      layer(go(.82,.94),()=>txt('forces the same table.',905,563,41,mint,'m',525));
    });
  }else if(k===6){
    title('Find the matching column');
    const rs=['× ¼','× ½','Q','× 2','× 4'],cols=['0','¼','½','1','2','4'];
    const a=go(.24,.4),h=go(.53,.71),on=go(.7,.8);
    const y0=269;
    txt('Table',145,191,26,dim,'b');txt('(A, A)',320,191,31,honey,'m');
    frame(320,373,114,320,honey);
    for(let i=0;i<5;i++){
      const yy=y0+i*53;txt(rs[i],145,yy,28,dim,'m');dot(320,yy,i===4,12,i===4?mint:'#899eb8');
    }
    layer(a,()=>{
      txt('Columns along E’s axis in row E',820,135,26,dim,'b');
      for(let j=0;j<6;j++){
        const x=558+j*105;
        layer(j===1?on:0,()=>frame(x,373,80,320,pink));
        txt(cols[j],x,191,32,j===1?pink:ink,'m');
        for(let i=0;i<5;i++)dot(x,y0+i*53,j===5-i,12,j===5-i?mint:'#899eb8');
      }
    });
    layer(h,()=>arrow(388,y0+4*53,517,y0+4*53,pink,h,2.5));
    layer(on,()=>{txt('R(A, A)',324,589,38,honey,'m');arrow(414,581,505,581,dim);arrow(505,595,414,595,dim);txt('R(E, P)',602,589,38,pink,'m');lin(739,556,739,621,edge,2);txt('N(A)  =  ¼',941,589,43,ink,'m')})
  }else if(k===7){
    title('Why a quarter?');
    const appear=go(.018,.09),show=go(.39,.47),move=go(.695,.83),sq=go(.84,.94);
    const row=(x,y,name,co)=>txt(name,x,y,70,co,'mi');
    layer(appear,()=>{
      txt('R (',378,319,65,ink,'m');txt(',',630,324,64,ink,'m');txt(')',916,319,65,ink,'m');
      layer(1-show,()=>{row(520,319,'A',honey);row(767,319,'A',honey)});
      layer(show,()=>{
        const hx=468,ex=550,rx=762;
        txt('E',ex-56*move,319,66,ink,'mi');txt('E',856,319,66,ink,'mi');
        txt('½',mix(hx,685,move),319-115*Math.sin(pi*move),66,honey,'m');
        txt('½',rx+22*move,319,66,honey,'m');layer(move,()=>txt('·',737,319,61,dim,'m'));
      });
      layer(1-sq,()=>{
        txt('Row',498,449,27,dim,'b');txt('Column',774,449,27,dim,'b');
        lin(409,399,583,399,honey,3,1-move);lin(680,399,870,399,honey,3)
      });
      layer(sq,()=>{txt('N(A)  =  ½ × ½  =  ¼',640,530,56,mint,'m')})
    })
  }else if(k===8||k===9){
    const fin=k===9,OX=361,OY=405,R=208,
      h=fin?1:go(.07,.2),v=fin?1:go(.22,.32),j=fin?1:go(.49,.6),tan=fin?1:go(.62,.76),lit=fin?1:go(.8,.9);
    const xa=OX+R/2,ya=OY-R/2,xj=OX+R,yj=OY-R;
    ring(OX,OY,R);
    lin(OX-R-14,OY,OX+R+27,OY,edge,1.6);lin(OX,OY+R+10,OX,OY-R-28,edge,1.6);
    lin(OX,OY,xa,OY,honey,4,h);lin(xa,OY,xa,ya,lav,4,v);
    layer(h,()=>txt('½',OX+R*.25,OY+26,25,honey,'m'));
    layer(v,()=>{txt('½',xa+22,OY-52,25,lav,'m');lin(OX,OY,xa,ya,ink,2.4);});
    layer(tan,()=>{lin(OX-81,yj,xj+42,yj,dim,1.5,1,true);lin(xj,OY+78,xj,yj-38,dim,1.5,1,true)});
    layer(j,()=>lin(xa,ya,xj,yj,mint,2,j,true));
    circlePoint(OX,OY,'O',dim,27,-14,24);
    circlePoint(xj,OY,'E',mint,29,0,25);circlePoint(OX,yj,'G',mint,-30,0,25);
    circlePoint(OX+R*h/2,OY-R*v/2,v>.87?'C':'',lav,-28,-14,28);
    if(j>0)circlePoint(xa+j*R/2,ya-j*R/2,j>.92?'J':'',mint,-24,18,29);
    if(!fin){
      txt('A point off the axis',898,152,44,ink,'m');
      layer(go(.27,.39),()=>txt('C  =  (½, ½)',900,261,47,lav,'m'));
      layer(j,()=>txt('2C  =  J',903,364,48,mint,'m'));
      layer(lit,()=>{
        txt('Q(J, C)',851,475,38,ink,'m');dot(984,475,1,14);
        txt('Double',829,564,28,dim,'b');txt('(C, C)',960,564,34,lav,'m');dot(1053,564,1,14)
      })
    }else{
      txt('Double',909,135,43,ink,'m');
      txt('O',762,223,26,dim,'mi');txt('P',848,223,26,pink,'mi');txt('A',934,223,26,honey,'mi');
      txt('E',1020,223,26,mint,'mi');txt('B',1106,223,26,sea,'mi');
      txt('E',688,286,29,mint,'mi');
      for(let i=0;i<5;i++)dot(762+i*86,286,i===2,13);
      layer(go(.21,.36),()=>frame(934,256,64,126,honey));
      layer(go(.44,.58),()=>txt('N(C)  =  ½',910,402,52,mint,'m'));
      layer(go(.78,.91),()=>{txt('¼',805,501,49,honey,'m');txt('+',873,501,40,dim,'m');txt('¼',942,501,49,lav,'m');txt('=  ½',1047,501,49,ink,'m')});
    }
  }else if(k===10){
    title('Could a relationship stay hidden?');
    const u=go(.19,.7)*4,s=[1,2,4,.25,.5][Math.round(u)],q=go(.68,.79);
    grid(351,389,small,91,{mul:s,bands:[[0,lav]],mark:[[0,0,lav]],fade:(i,j)=>i===0?1:.68});
    txt(s===1?'Original table':'Scale by '+({2:'2',4:'4',.5:'½',.25:'¼'}[s]),319,617,28,dim,'b');
    for(let i=0;i<5;i++){
      const y=189+70*i;layer(go(i*.09,i*.09+.08),()=>{
        txt(['Q','× 2','× 4','× ¼','× ½'][i],826,y,30,dim,'m');
        txt('(O, O)',957,y,34,lav,'m');dot(1095,y,0,15,lav)
      })
    }
    layer(q,()=>txt('What about the next table?',958,595,32,honey,'m',515));
  }else if(k===11){
    title('Start with just one yes');
    const u=go(.21,.39),j=go(.47,.6),v=go(.66,.87);
    lin(135,400,607,400,edge,2.4);
    circlePoint(186,400,'O',dim,41);circlePoint(337,400,'X',honey,43,0,35);
    layer(u,()=>{
      circ(186,400,326,'#46778c',false,2,.255,-.8);
      circlePoint(512,400,j>.4?'G':'',mint,44,0,35);
      arrow(351,359,497,359,mint,v,2.5)
    });
    txt('Q(X, t)',774,196,39,ink,'m');dot(928,195,1,14);
    layer(j,()=>{txt('Q(G, G)',774,304,39,mint,'m');dot(928,303,1,14);txt('Unit',1033,303,27,dim,'b')});
    layer(v,()=>{frame(915,459,472,118,honey);txt('Row X in T',814,459,31,honey,'m');txt('=',921,459,32,dim,'m');txt('Row G in Q',1020,459,31,mint,'m');
      dot(916,574,1,14);txt('T(X, G)',811,575,39,ink,'m')})
  }else if(k===12){
    const u=go(.15,.32),v=go(.415,.5),flip=go(.51,.68),w=go(.69,.83);
    title('Follow the same yes');
    const centers=[239,640,1041],names=['Q','T','Transpose of T'];
    for(let a=0;a<3;a++){
      const cx=centers[a];
      layer(a===0?1:a===1?u:v,()=>{
        txt(names[a],cx,201,32,a===0?mint:a===1?honey:lav,'b',330);
        const Y=389;
        for(let j=0;j<2;j++){
          txt(['X','G'][j],cx+98*j-49,Y-126,27,[honey,mint][j],'mi');
          txt(['X','G'][j],cx-126,Y+98*j-49,27,[honey,mint][j],'mi');
        }
        for(let j=0;j<3;j++){lin(cx-98+j*98,Y-98,cx-98+j*98,Y+98,edge,1.5);lin(cx-98,Y-98+j*98,cx+98,Y-98+j*98,edge,1.5)}
        if(a===2)lin(cx-98,Y-98,cx+98,Y+98,lav,2,1,true);
        const ax=cx+(a===2?-49:49),ay=Y+(a===1?-49:49);
        if(a===0)dot(ax,ay,1,16);
        if(a===1&&u===1)dot(ax,ay,1,16);
        if(a===2&&v===1)dot(cx+49-98*flip,Y-49+98*flip,1,16);
        layer(a===2?w:1,()=>txt(['(G, G)','(X, G)','(G, X)'][a],cx,553,41,[mint,honey,lav][a],'m'))
      })
    }
    if(u<1)flight(288,438,689,340,u,mint,-51,16);
    if(v<1)flight(689,340,1090,340,v,mint,-43,16);
    layer(u,()=>arrow(367,377,463,377,dim));layer(v,()=>arrow(765,377,862,377,dim));
  }else if(k===13){
    title('Read T through its transpose');
    const u=go(.12,.34),v=go(.36,.5),w=go(.525,.58),q=go(.66,.86);
    const a=268,b=628,y=333;
    txt('X',a,y,68,honey,'mi');layer(u,()=>{arrow(a+60,y,b-62,y,mint,u);txt('Match the row',448,278,28,dim,'b');txt('G',b,y,68,mint,'mi')});
    layer(v,()=>{arrow(b+63,y,825,y,lav,v);txt('Transpose',766,278,27,lav,'b');txt('(G, X)',930,y,52,ink,'m')});
    layer(w,()=>dot(1051,y,1,22));
    layer(q,()=>{frame(638,527,540,115,mint);txt('Read-through at (X, X)',589,527,36,ink,'m',395);dot(837,527,1,17)});
  }else{
    const u=go(.26,.33),v=go(.43,.5);
    layer(1-go(.615,.659),()=>{
      title('What does zero mean?');
      txt('A yes in row X of Q',306,220,34,honey,'m');txt('Some R says yes at (X, X)',920,220,35,mint,'m',486);arrow(506,220,659,220,dim,go(.05,.25));
      layer(u,()=>{txt('Unit against zero',340,343,34,lav,'m');txt('Always no',866,343,34,lav,'m');arrow(506,343,659,343,dim)});
      layer(v,()=>{lin(220,427,1060,427,edge,2);txt('N(X) = 0',365,521,49,mint,'m');arrow(492,516,577,516,dim);arrow(577,531,492,531,dim);txt('X has a blank row',807,521,47,ink,'m')})
    });
    layer(go(.659,.70),()=>{
      txt('Two different kinds of no',640,119,52,ink,'m');
      for(let i=0;i<2;i++){
        const x=393+i*494,nm=['A','O'][i],co=[honey,lav][i];
        txt('Q('+nm+', '+nm+')',x-38,252,42,co,'m');dot(x+89,252,0,16,co);
        for(let j=0;j<5;j++)dot(x-112+j*56,339,i===0&&j===4,13);
        txt(['N(A)  =  ¼','N(O)  =  0'][i],x,441,49,ink,'m')
      }
      lin(640,196,640,490,edge,1.5);txt('Next     ·     Why do the squares add?',640,597,28,mint,'b')
    })
  }
  c.restore()
}
