  // A direction is a family of tests. Only windows of the full tables are drawn.
  if(k>=16 && k<=23){
    const pc=s=>({A:honey,Y:lav,C:mint,B:honey,'2G':lav,E:honey,G:lav,J:sea,P:pink,O:dim,h:honey,T:honey}[s]||ink);
    const rn=['O','A','Y','C'],cn=['B','2G'];
    const between=(a,b,d,e)=>go(a,b)*(1-go(d,e));
    const change=(u,a,b)=>{layer(1-u,a);layer(u,b)};
    function ping(x,y,col,v,r=13){
      if(v>0&&v<1)layer(Math.sin(pi*v),()=>circ(x,y,r+20*v,col,false,2))
    }
    function axes(x,y,m,n,sx,sy){
      lin(x-sx*.63,y-sy*.56,x+sx*(m-.54),y-sy*.56,edge,1.6);
      lin(x-sx*.55,y-sy*.66,x-sx*.55,y+sy*(n-.49),edge,1.6)
    }
    // In Q, column B picks out the horizontal half step and 2G the vertical one.
    const bit=(i,j)=>(i&(1<<j))!==0;
    const qx=817,qy=256,qw=188,qh=78;
    function rowhead(x,y,dy,step=1){
      rn.forEach((v,i)=>txt(v,x,y+dy*i,35*step,pc(v),'mi'));
    }
    if(k===16){
      title('What can each column see?');
      const horiz=between(.105,.20,.68,.76),vert=go(.745,.835),flatten=between(.50,.625,.672,.763),up=go(.825,.935),turn=go(0,.103);
      const x=176,y=460,w=233,dx=x+w*.5*up,dy=y-w*.5*flatten;
      const yy=y-w*(1-.5*flatten),xx=x+w*(1-.5*up);
      // Collapse onto the surviving coordinate without conflating the original names.
      const tipX=x+w+w*Math.cos(pi/2*turn),tipY=y-w*Math.sin(pi/2*turn);
      layer(1-.82*(flatten+up),()=>{
        lin(x,y,x+w,y,honey,4);lin(x+w,y,tipX,tipY,lav,4);
        lin(x,y,x,y-w,dim,1.6,turn,true);lin(x,y-w,x+w,y-w,dim,1.6,turn,true);
        lin(x,y,tipX,tipY,mint,2.5,turn)
      });
      for(let j=0;j<2;j++){
        const a=x+j*w,b=y-j*w;
        layer(flatten,()=>lin(a,y-w,a,y,edge,1.8,1,true));
        layer(up,()=>lin(x,b,x+w,b,edge,1.8,1,true));
      }
      layer(flatten,()=>lin(x,dy,x+w,dy,honey,4));
      layer(up,()=>lin(dx,y,dx,y-w,lav,4));
      for(let i=0;i<4;i++){
        const label=rn[i],vx=i&1?xx:dx,vy=i<2?dy:yy;
        const shiftX=(i&1?1:-1)*(25-20*flatten),shiftY=(i<2?1:-1)*(23+14*flatten);
        layer(i>=2?turn:1,()=>circlePoint(vx,vy,label,pc(label),shiftY,shiftX,31));
      }
      layer(flatten,()=>txt('The upward step disappears.',300,560,29,honey,'',535));
      layer(up,()=>txt('The sideways step disappears.',300,560,29,lav,'',535));
      axes(qx,qy,2,4,qw,qh);rowhead(qx-qw*.83,qy,qh);
      txt('Q',qx-qw*.83,qy-83,33,dim,'m');
      for(let j=0;j<2;j++){
        const lx=qx+qw*j,active=j?vert:horiz,covered=j?horiz:vert,co=j?lav:honey;
        layer(active,()=>frame(lx,qy+qh*1.5,155,qh*4-.5,co,.065));
        layer(1-.92*covered,()=>{
          txt(j?'Vertical':'Horizontal',lx,qy-121,23,co,'b');
          txt(cn[j],lx,qy-81,35,co,'mi');
          for(let i=0;i<4;i++){
            const hit=bit(i,j),ly=qy+qh*i,sign=hit?1:-1;
            const focus=j?go(.775+(hit?.065:0),.866+(hit?.065:0)):go(.27+(hit?.12:0),.37+(hit?.12:0));
            dot(lx,ly,hit,15,hit?mint:dim);
            layer(active*focus,()=>{
              lin(lx+sign*23,ly,lx+sign*45,ly,co,2);
              if((j?i%2<1:i<2))lin(lx+sign*45,ly,lx+sign*45,ly+qh*(2-j),co,2);
            });
            ping(lx,ly,co,focus,15)
          }
        });
        layer(covered,()=>{
          c.fillStyle=dark;c.beginPath();c.roundRect(lx-77,133,154,399*covered,11);c.fill();
          layer(covered,()=>{for(let t0=-1;t0<=1;t0++)lin(lx-13+t0*16,345,lx+13+t0*16,319,edge,2.5)})
        })
      }
    }
    if(k===17){
      title('How does the table recognise a right angle?');
      const cols=['O','A','E','B','J','G'],rows=['O','A','E','B','G'];
      const x=190,y=246,s=75,h=65,a=go(.17,.255),b=go(.33,.49),r=go(.5,.58),test=go(.655,.75),miss=go(.83,.93);
      const a0=1-go(.635,.678),quiet=go(.70,.80);
      axes(x,y,6,5,s,h);
      txt('Q',x-72,y-64,32,ink,'m');
      layer(a*a0,()=>frame(x+s*2.5,y+h*2,446,56,honey));
      layer(r*a0,()=>frame(x+s*4,y+h*3,57,188,sea));
      layer(test,()=>frame(x+s*1.5,y+h*4,296,57,lav));
      layer(test,()=>frame(x+s*1.5,y-64,296,50,honey));
      cols.forEach((v,i)=>txt(v,x+i*s,y-64,31,pc(v),'mi'));
      rows.forEach((label,i)=>{
        const ty=y+h*i;
        layer((i===2?a:b)*a0,()=>{if(i<4)dot(x-122,ty,true,5,honey)});
        txt(label,x-72,ty,32,pc(label),'mi');
        for(let j=0;j<6;j++){
          const yes=[[ ],[3],[2,4],[1],[4,5]][i].includes(j),tx=x+j*s;
          const fade=(i===2||i===4)?1:1-.75*a*(1-b);
          layer(fade*(1-(i===4&&j<4?0:.67*quiet)),()=>dot(tx,ty,yes,13));
          if(i===4&&j<4)ping(tx,ty,lav,go(.705+.04*j,.795+.04*j));
          if(j===4&&(i===2||i===4))ping(tx,ty,sea,r)
        }
      });
      const zx=903;
      layer(1-go(.17,.22),()=>{
        txt('One test?',zx,277,39,ink,'m');
        layer(go(.055,.134),()=>txt('We need the whole direction.',zx,364,30,honey,'',475))
      });
      layer(a*a0,()=>{
        txt('E’s axis',zx,205,40,honey,'m');
        layer(go(.24,.33),()=>txt('Same row as E',zx,275,29,ink));
        layer(b,()=>{txt('or no shared yes with E',zx,319,29,ink);lin(zx-177,358,zx+177,358,edge,2);
          txt('O     A     E     B     …',zx,406,40,honey,'m')});
        layer(r,()=>{txt('E and G both see J.',zx,501,29,sea,'b')})
      });
      layer(test,()=>{
        txt('Test every point',zx,202,40,ink,'m');txt('on E’s axis.',zx,249,40,honey,'m');
        lin(zx-199,364,zx+199,364,honey,3);
        for(let j=0;j<7;j++){
          let px=zx+56*(j-3);
          circ(px,364,5,honey,true);
          layer(go(.70+.025*j,.758+.025*j),()=>dot(px,424,false,12,lav))
        }
        txt('G',zx-226,424,31,lav,'mi');
        layer(miss,()=>{txt('Every answer is no.',zx,504,30,ink,'b');
          txt('Perpendicular directions',zx,557,29,mint,'b')})
      });
      txt('A window into Q',x+2.45*s,582,23,dim);
    }
    if(k===18||k===19){
      const second=k===19;
      const show=(a,b)=>second?1:go(a,b),later=(a,b)=>second?go(a,b):0;
      const guess=show(.387,.465),dest=show(.52,.62),row=show(.649,.852),trace=later(.18,.29),glide=later(.294,.483),deny=later(.522,.613),proof=later(.686,.741);
      const left=371,right=952,gy=338,yy=452;
      function commas(x,y){
        for(const dx of [-139,-90,90,139])txt('…',x+dx,y-5,27,dim);
      }
      function label(x,name,col){
        txt(name,x,162,29,col,'b');
        txt('Horizontal tests',x,215,26,honey,'b');
        lin(x-193,281,x+183,281,edge,1.6);
        lin(x-174,240,x-174,495,edge,1.6)
      }
      layer(1-later(.64,.686),()=>{
        title(second?'Where was the column borrowed from?':'Suppose Y could see a horizontal test.');
        label(left,'Original table Q',dim);
        layer(dest,()=>label(right,'Allowed table R',dim));
        txt('G',left-217,gy,35,lav,'mi');
        txt('Y',left-217,yy,35,lav,'mi');
        layer(dest,()=>txt('G',right-217,gy,35,lav,'mi'));
        layer(show(.046,.164)*(1-trace),()=>frame(left,yy,330,63,lav));
        layer(row*(1-trace),()=>frame(right,gy,330,63,lav));
        layer(deny,()=>frame(left,gy,330,63,pink));
        layer(dest*trace,()=>frame(right,342,67,215,honey));
        const h=left-48,b=left+48;
        txt('h',h,256,31,honey,'mi');
        layer(dest,()=>txt('h',right,256,31,honey,'mi'));
        layer(glide,()=>txt('k',b,256,31,honey,'mi'));
        for(let i=-3;i<=3;i++){
          const x=left+48*i;
          dot(x,gy,0,13,lav);
          ping(x,gy,pink,later(.455+.016*(i+3),.527+.016*(i+3)));
        }
        for(const sign of [-1,1]){
          txt('…',left+sign*126,yy-5,30,dim);
          layer(row,()=>txt('…',right+sign*126,gy-5,30,dim));
          layer(dest,()=>txt('…',right+sign*126,424,28,edge));
        }
        layer(show(.245,.318),()=>frame(h,yy,50,53,honey));
        change(guess,()=>txt('?',h,yy,40,honey,'m'),()=>dot(h,yy,1,14,pink));
        if(row>0&&row<1){
          const x=mix(h,right,row),y=mix(yy,gy,row)+42*Math.sin(pi*row);
          frame(x+48*(1-row),y,330,63,lav,.13);
          for(const sign of [-1,1])txt('…',x+48*(1-row)+sign*126,y-5,30,dim);
        }
        if(row<1)flight(h,yy,right,gy,row,pink,42,14);else dot(right,gy,1,14,pink);
        if(glide>0&&glide<1){
          const x=mix(right,b,glide),y=gy-68*Math.sin(pi*glide);
          frame(x,y,67,206,honey);
          flight(right,gy,b,gy,glide,pink,-68,14)
        }
        layer(glide,()=>{
          layer((1-deny)*.8,()=>dot(b,gy,1,12,pink));
          for(const d of [-1,1])lin(b-19,gy-19*d,b+19,gy+19*d,pink,3,deny);
        });
        layer(1-dest,()=>{txt('Y lies on G’s axis.',right,341,34,lav,'m');layer(guess,()=>{dot(right-78,421,1,14,pink);txt('Supposed yes',right+42,421,26,pink,'b')})});
        layer(dest*(1-trace),()=>{txt('G borrows the entire row of Y.',640,562,31,ink,'b');arrow(574,399,679,399,lav,show(.62,.72))});
        layer(trace*(1-deny),()=>txt('Column h must come from E’s axis.',640,562,31,honey,'b'));
        layer(deny,()=>txt('G says no on the entire axis.',640,562,31,pink,'b'))
      });
      layer(proof,()=>{
        title('The two directions miss each other');
        const rise=later(.855,.929);
        const base=628,hy=332;
        for(const j of [0,1])layer(j?rise:1,()=>{
          const y=hy-92+j*184;
          txt(j?'Horizontal point':'Vertical point',301,y,36,j?honey:lav,'m');
          txt(j?'Vertical test':'Horizontal test',808,y,36,j?lav:honey,'m');
          arrow(475,y,628,y,dim,j?rise:proof,2.2);
          dot(1021,y,0,17,dim);txt('No',1098,y,31,ink,'b')
        });
        layer(rise,()=>{lin(216,509,1068,509,edge,1.8);txt('In every allowed table',640,566,29,mint,'b')});
      });
    }
    if(k===20||k===21){
      const second=k===21;
      const ux=203,uy=440,w=217,vert=second?go(.508,.573):0,reset=second?between(.48,.525,.553,.59):0;
      const a=second?1:go(.01,.089),b=second?1:go(.103,.22),z=second?1:go(.395,.595);
      const slide=second?(p<.54?1:go(.592,.717)):go(.64,.818);
      const glyph=second?(p<.54?1:go(.69,.76)):go(.82,.90);
      const reps=second?(p<.54?go(.036,.153):go(.695,.803)):0;
      const agree=second?(p<.54?go(.173,.322):go(.764,.91)):0;
      if(!second)title('Move both points together');
      else title('A column keeps its direction');
      const horiz=vert<.5,hi=horiz?honey:lav;
      const key=horiz?'A':'Y',test=horiz?'B':'2G';
      layer(1-reset,()=>{
        layer(1-reps*.23,()=>{
          lin(ux-63,uy,ux+w+55,uy,edge,2);
          lin(ux,uy+37,ux,uy-w-43,edge,2);
          lin(ux+w,uy,ux+w,uy-w,edge,1.5,1,true);
          lin(ux,uy-w,ux+w,uy-w,edge,1.5,1,true);
          for(const i of [0,1]){
            const x=ux+i*(horiz?0:w),y=uy-i*(horiz?w:0);
            const xx=x+(horiz?w:0),yy=y-(horiz?0:w);
            layer(z,()=>arrow(x+(horiz?17:0),y-(horiz?0:17),xx-(horiz?17:0),yy+(horiz?0:17),hi,.995,2.3))
          }
        });
        const rx=ux+(horiz?slide*w:0),ry=uy-(horiz?0:slide*w);
        layer(a,()=>{
          frame(rx+(horiz?0:w*.5),ry-(horiz?w*.5:0),horiz?56:w+56,horiz?w+56:56,hi,.10);
          lin(rx,ry,rx+(horiz?0:w),ry-(horiz?w:0),horiz?lav:honey,5)
        });
        for(let i=0;i<4;i++){
          const name=rn[i],x=ux+(i&1?w:0),y=uy-(i>=2?w:0);
          const isStart=horiz?i%2===0:i<2;
          layer(.5+.5*(isStart?1-slide:slide),()=>circlePoint(x,y,name,pc(name),i>=2?-54:54,(i%2?13:-13),34));
        }
        for(let i=0;i<2;i++){
          const x=rx+i*(horiz?0:w),y=ry-i*(horiz?w:0);
          glow(x,y,26,hi,.3);circ(x,y,13,hi,false,2.8)
        }
        layer(z,()=>txt(horiz?'Same step to the right':'Same step upwards',312,565,28,hi,'b'));
        // Example table can change the common answer, never the agreement.
        const baseX=866,baseY=239,s=71,dx=166;
        layer(b,()=>{
          txt(second?(horiz?'Horizontal tests':'Vertical tests')+'   ·   R scales by 4':'Horizontal test B',second?924:879,139,28,hi,'b');
          lin(baseX-68,baseY-9,baseX+(second?dx:0)+100,baseY-9,edge,1.6);
          lin(baseX-60,baseY-66,baseX-60,baseY+26+s*3+32,edge,1.6);
          txt(test+' in Q',baseX+23,baseY-41,31,hi,'mi');
          rowhead(baseX-123,baseY+26,s,.92);
          if(second)layer(reps,()=>txt(key+' in R',baseX+dx+23,baseY-41,31,hi,'mi'));
          layer(reps,()=>frame(baseX+dx+23,baseY+26+1.5*s,92,4*s-4,hi,.105));
          for(let i=0;i<4;i++){
            const x=baseX+23,y=baseY+26+i*s,v=bit(i,horiz?0:1),emph=v?glyph:1-glyph;
            layer(.23+.77*emph,()=>dot(x,y,v,14,v?mint:dim));
            if(emph>0)layer(emph,()=>frame(x,y,66,57,hi,.12));
            if(second)layer(reps*(v?1:.34),()=>dot(x+dx*reps,y,v,14,v?mint:dim));
            if(v&&second){
              ping(x+dx,y,mint,agree);
              layer(agree,()=>lin(x+dx+18,y,x+dx+57,y,hi,2));
            }
          }
          if(second)layer(agree,()=>lin(baseX+dx+80,baseY+26+(horiz?1:2)*s,baseX+dx+80,baseY+26+s*3,hi,2));
          if(!second){
            change(glyph,()=>txt('O and Y agree.',903,563,32,dim,'m'),()=>txt('A and C agree.',903,563,32,mint,'m'))
          }else{
            layer(agree,()=>{
              txt('R(C, '+key+')',761,563,35,mint,'m');
              arrow(842,558,933,558,dim,1,2);arrow(933,569,842,569,dim,1,2);
              txt('R('+key+', '+key+')',1022,563,35,hi,'m');
            });
          }
        })
      });
    }
    if(k===22){
      title('Measure a cell away from the diagonal');
      const calc=go(.08,.22),pair=go(.30,.48),match=go(.49,.6),zero=go(.65,.76),none=go(.80,.91);
      const ys=262,hy=71,labels=['× ½','Q','× 2','× 4'];
      txt('Table',167,190,26,dim,'b');
      for(let i=0;i<4;i++)txt(labels[i],167,ys+i*hy,30,dim,'m');
      lin(110,222,1174,222,edge,1.7);
      lin(257,164,257,525,edge,1.7);
      function col(x,caption,co,op,hit,focus){
        layer(op,()=>{
          txt(caption,x,190,33,co,'m');
          layer(focus,()=>frame(x,ys+hy*1.5,122,hy*4+8,co,.085));
          for(let i=0;i<4;i++){
            const yes=i===3&&hit,y=ys+i*hy;
            layer(go(.03+i*.018,.12+i*.018),()=>dot(x,y,yes,14,yes?mint:dim));
            if(yes)ping(x,y,mint,match);
          }
        });
      }
      col(380,'(C, A)',honey,1,1,calc);
      col(603,'(E, P)',pink,pair,1,pair);
      layer(pair,()=>arrow(455,ys+hy*3,527,ys+hy*3,dim,pair));
      layer(match,()=>{txt('A quarter',490,563,33,ink,'m');txt('¼',490,ys+hy*1.5,48,pink,'m')});
      layer(zero,()=>lin(714,157,714,527,edge,1.6));
      col(820,'(A, Y)',lav,zero,0,zero);col(1079,'(E, O)',dim,zero,0,none);
      layer(zero,()=>txt('No in every allowed table',953,565,27,lav,'b',417));
      layer(none,()=>txt('0',949,ys+hy*1.5,47,lav,'m'))
    }
    if(k===23){
      title('Two squares in the same row');
      const x=492,y=261,sx=186,sy=107,t1=go(.14,.315),t2=go(.385,.489),join=go(.53,.654),cover=go(.775,.859);
      const keys=['A','Y','C'];
      axes(x,y,3,3,sx,sy);
      txt('Reading',x-178,y-102,26,dim,'b');
      layer(join,()=>frame(x+sx,y+2*sy,3*sx-20,sy-13,mint,.075));
      for(let i=0;i<3;i++){
        const k0=keys[i],co=pc(k0);
        txt(k0,x+sx*i,y-102,39,co,'mi');txt(k0,x-174,y+sy*i,39,co,'mi');
        for(let j=0;j<3;j++){
          const xx=x+sx*j,yy=y+sy*i;
          if(i===j&&i<2){
            const u=i===0?t1:t2;
            frame(xx,yy,113,sy-20,co,.095);
            txt('¼',xx,yy,55,co,'m');
            if(u>0){
              const a=xx-(i?17:66)*Math.sin(pi*u),b=mix(yy,y+2*sy,u);
              layer(smooth(u*5),()=>{
                glow(a,b,53,co,.16);txt('¼',a,b,55,co,'m');
                ping(a,b,co,smooth((u-.7)/.3),30)
              })
            }
          }else if(i===2&&j===2){
            layer(1-cover,()=>txt('…',xx,yy-9,36,dim,'m'));
            layer(cover,()=>{frame(xx,yy,101,68,mint,.11);txt('?',xx,yy,52,mint,'m')})
          }else if(i<2&&j<2)txt('0',xx,yy,42,dim,'m');
          else if(j===2)txt('–',xx,yy,36,edge,'m');
        }
      }
      layer(join,()=>{
        change(cover,()=>txt('Both readings are now in row C.',640,580,28,mint,'b'),
          ()=>txt('Can we recover the last reading?',640,580,28,mint,'b'));
      })
    }
  }
