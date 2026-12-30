  // Reading a sum. Each grid is a window in the real picture. In the
  // composition below an arrow from O names a step, even after copying it.
  if(k>=24&&k<=31){
    const nameCol=a=>({O:dim,P:pink,D:sea,A:honey,Y:lav,C:mint,E:honey,G:lav,J:ink,B:honey,'2J':ink}[a]||dim);
    const xy={O:[0,0],P:[.25,0],D:[.25,.25],A:[.5,0],Y:[0,.5],C:[.5,.5],E:[1,0],G:[0,1],J:[1,1],B:[2,0],'2J':[2,2]};
    const at=(a)=>[141+352*xy[a][0],520-352*xy[a][1]];
    const show=(a,u=1,dx=0,dy=35)=>layer(u,()=>circlePoint(...at(a),a,nameCol(a),dy,dx,31));
    const between=(a,b,d,e)=>go(a,b)*(1-go(d,e));
    const say=(text,y=550,col=ink,sz=31)=>txt(text,905,y,sz,col,'',608);
    const pair=(a,b,u,co=mint,w=3,dash=false)=>lin(...at(a),...at(b),co,w,u,dash);
    function stage(axis=1,steps=1,quarter=0,half=0){
      lin(88,520,549,520,edge);lin(141,562,141,142,edge);
      layer(steps,()=>{
        pair('O','A',1,honey,4);pair('O','Y',1,lav,4);
        pair('A','C',1,lav,2,true);pair('Y','C',1,honey,2,true)
      });
      layer(axis,()=>{lin(118,543,512,149,sea,3,axis);pair('O','C',1,mint,4)});
      show('O',1,-22,29);show('A');show('Y',1,-29,0);show('E');
      show('C',1,-36,-20);show('J',k===25?1:axis,36,-10);show('D',half,-34,-17);show('P',quarter);
    }
    // Exact lookup for Q or the table with row multiplier m.
    function answer(a,b,m=1){
      const [x,y]=xy[a],[u,v]=xy[b];return m*(x*u+y*v)===1
    }
    const rx=758,ry=317,dx=112,dy=95;
    function board(rows,cols,m=1,heading='Original table',op=1){
      layer(op,()=>{
        say(heading,151,dim,29);
        const xo=rx+(4-cols.length)*dx/2;
        lin(xo-dx*.58,ry-dy*.5,xo+dx*(cols.length-.48),ry-dy*.5,edge,1.6);
        lin(xo-dx*.51,ry-dy*1.26,xo-dx*.51,ry+dy*(rows.length-.5),edge,1.6);
        cols.forEach((a,i)=>txt(a,xo+dx*i,ry-dy*.94,35,nameCol(a),'mi'));
        rows.forEach((a,j)=>{
          txt(a,xo-dx*1.06,ry+dy*j,37,nameCol(a),'mi');
          cols.forEach((b,i)=>dot(xo+dx*i,ry+dy*j,answer(a,b,m),13));
        });
      })
    }
    function focus(i,j,n,h,col,u){
      layer(u,()=>frame(rx+(i+(n-1)/2)*dx,ry+(j+(h-1)/2)*dy,n*dx-19,h*dy-20,col,.10));
    }
    if(k===24){
      title('Can we just add two dots?');
      const l=go(.156,.267),r=go(.362,.47),z=go(.545,.655),end=go(.70,.825);
      lin(159,243,1121,243,edge,2);arrow(200,243,640,243,honey,l,5);arrow(640,243,1080,243,honey,r,5);
      circlePoint(200,243,'O',dim,36);circlePoint(640,243,'A',honey,36);circlePoint(1080,243,'E',honey,36);
      layer(l,()=>txt('½',420,193,46,honey,'m'));layer(r,()=>txt('½',860,193,46,honey,'m'));
      for (const [x,op,s,yes] of [[288,l,'E  asks  A',false],[640,r,'E  asks  A',false],[992,z,'E  asks  A + A',true]]){
        layer(op,()=>{txt(s,x,375,34,ink,'m');dot(x-40,450,yes,15);
          txt(yes?'yes':'no',x+26,450,33,yes?mint:dim,'b')});
      }
      layer(z,()=>frame(992,413,281,141,mint,.05));
      layer(end,()=>txt('What allows us to add the readings?',640,567,37,ink,'m'));
    }
    if(k===25||k===26){
      const a=k===25,axis=a?go(.31,.55):1;
      title(a?'One shared yes':'Every test on the same axis');
      stage(axis,1,0,a?go(.46,.56):1);
      const d1=a?0:go(.34,.43),d2=a?0:go(.51,.60);
      for(const [m,h,u] of [[1,'Original table',1-d1],[2,'Doubling table',d1*(1-d2)],[4,'Quadrupling table',d2]]){
        board(['C','E'],['O','D','C','J'],m,h,u);
      }
      const here=a?go(.03,.16):1;
      const shift=a?go(.602,.717):between(.185,.265,.34,.416);
      focus(3-2*shift-d1-d2,0,1,2,sea,here);
      const test=a?mix(1,.25,shift):mix(mix(1,.25,shift),mix(.5,.25,d2),d1);
      layer(here,()=>circ(141+352*test,520-352*test,22,sea,false,3));
      if(a){
        layer(here*(1-go(.35,.408)),()=>say('C and E both say yes to J.',540,mint));
        layer(go(.409,.48),()=>say('On this line, the rows always agree.',540,sea));
        layer(go(.735,.846),()=>say('D and J share no yes.',587,dim,24));
      }else{
        layer(1-go(.265,.33),()=>say(shift>.5?'D and J share no yes.':'J tests both rows.',540,ink));
        layer(go(.32,.40)*(1-go(.65,.73)),()=>say('The test moves along the same line.',538,sea));
        layer(go(.65,.73),()=>{say('We can switch rows on this line.',542,mint);
          arrow(573,318,573,413,mint,go(.72,.87),3)});
      }
    }
    if(k===27){
      title('A bridge between the two rows');
      const half=go(.015,.12),a=go(.275,.40),b=go(.444,.558),z=go(.55,.673);
      stage(1,1,z,half);
      layer(half,()=>{circ(...at('D'),22,sea,false,2.5);txt('D is halfway to C.',321,605,26,sea)});
      board(['C','E'],['A','Y','D','P'],4,'Quadrupling table',go(.132,.24));
      focus(0,0,3,1,mint,a);focus(2,1,2,1,honey,z);
      arrow(rx+2*dx,ry+21,rx+2*dx,ry+dy-22,sea,b,3);
      layer(a,()=>say('Row C       A, Y and D match',513,mint,30));
      layer(z,()=>say('Row E       D and P match',557,honey,30));
      layer(go(.75,.878),()=>say('These matches hold in every allowed table.',602,dim,24));
    }
    if(k===28){
      title('Why does the copying rule apply?');
      stage(1,1,0,1);
      layer(go(.29,.40),()=>txt('C can borrow any nonblank row on this axis.',316,605,24,sea,'',531));
      const x=846,y=263,w=124,h=68;
      txt('Test row',683,y-h,26,dim,'b');
      ['A','Y','D'].forEach((a,i)=>txt(a,x+w*i,y-h,35,nameCol(a),'mi'));
      lin(x-63,y-34,x+w*2.5,y-34,edge);lin(x-65,y-90,x-65,y+4.48*h,edge);
      const ticks=[go(.15,.23),go(.25,.33),go(.35,.43),go(.45,.53),go(.69,.78)];
      ['D','C','J','2J','O'].forEach((a,i)=>{
        const v=ticks[i],sy=y+i*h;
        layer(v,()=>{
          const hot=1-(ticks[i+1]||0);
          layer(hot,()=>frame(889,sy,552,h-7,sea,.08));
          txt(i===4?'Blank':a,684,sy,31,nameCol(a),i===4?'':'mi');
          ['A','Y','D'].forEach((b,j)=>dot(x+j*w,sy,answer(a,b),11));
          if(a!=='2J')layer(hot,()=>circ(...at(a),22,sea,false,2.5));
          else layer(hot,()=>arrow(516,145,538,123,sea));
        })
      });
      layer(go(.55,.65),()=>txt('All three answers agree.',901,604,27,mint,'b'));
    }
    if(k===29||k===30){
      const prev=k===29,row=prev?0:go(.218,.304),
        u=prev?go(.336,.45):go(.537,.624),v=prev?go(.576,.67):go(.653,.755),
        first=prev?'A':'D',second=prev?'Y':'D',result=prev?'D':'P';
      title('Keep one step fixed');
      stage(1,.16,1,1);
      // Moving an arrow between two discrete choices illustrates the
      // replacement. The matching answers are asserted only at its ends.
      const vec=(from,to,u)=>xy[from].map((n,i)=>mix(n,xy[to][i],u));
      const [a,b]=vec(first,result,v),[e,f]=vec(second,result,u);
      const x1=141+a*352,y1=520-b*352,x2=x1+e*352,y2=y1-f*352;
      arrow(141,520,x1,y1,nameCol(v>.5?result:first),1,6);
      arrow(x1,y1,x2,y2,nameCol(u>.5?result:second),1,6);
      circ(x2,y2,16,ink,false,2.5);
      layer(1-smooth(2*row),()=>say('Row C',176,mint,37));layer(smooth(2*row-1),()=>say('Row E',176,honey,37));
      layer(1-smooth(2*row),()=>say('A, Y and D match',236,dim,28));layer(smooth(2*row-1),()=>say('D and P match',236,dim,28));
      const formula=(x,base,t)=>{
        const change=goHalf(t);
        layer(1-change,()=>txt(base,x,357-32*change,75,nameCol(base),'mi'));
        layer(change,()=>txt(result,x,389-32*change,75,nameCol(result),'mi'));
      };
      function goHalf(t){return smooth((t-.15)/.7)}
      formula(813,first,v);txt('+',905,357,55,dim,'m');formula(997,second,u);
      layer((prev?1:row)*(1-v),()=>{
        const pos=mix(997,813,u);
        frame(pos,356,102,111,sea,.08);
      });
      if(!prev)layer(1-smooth(2*row),()=>{say('D + D lands on C.',499,sea,32);say('Both rows agree here.',550,dim,28)});
      const op=prev?1:row;
      layer(smooth((op-.5)*2),()=>{
        const sy=504;
        txt(prev?'A + Y':'D + D',701,sy,37,ink,'m');
        arrow(767,sy,825,sy,dim,u);
        layer(u,()=>txt(prev?'A + D':'D + P',905,sy,37,ink,'m'));
        arrow(986,sy,1040,sy,dim,v);
        layer(v,()=>txt(prev?'D + D':'P + P',1111,sy,37,ink,'m'));
      });
      layer(v,()=>say(prev?'Same reading in row C':'The two quarter marks add to A.',589,prev?mint:pink,28));
    }
    if(k===31){
      const switchAt=go(.465,.565);
      layer(1-smooth(2*switchAt),()=>{
        title('Two quarter marks land on A');
        stage(.52,.4,1,1);arrow(...at('O'),...at('P'),pink,1,5);arrow(...at('P'),...at('A'),pink,1,5);
        circ(...at('A'),19,pink,false,2.5);
        say('P + P = A',203,ink,53);
        layer(go(.105,.227),()=>txt('¼  +  ¼  =  ½',905,324,67,pink,'m'));
        layer(go(.265,.351),()=>{say('Squared direct length',455,dim,31);say('0.5 square units',533,mint,51)});
      });
      layer(smooth(2*switchAt-1),()=>{
        title('Why did it fail on a straight path?');
        lin(93,378,604,378,edge,2);
        arrow(120,378,330,378,honey,1,5);arrow(330,378,540,378,honey,1,5);
        for(const [x,n] of [[120,'O'],[330,'A'],[540,'E']])circlePoint(x,378,n,nameCol(n),38,0,34);
        txt('½',225,332,44,honey,'m');txt('½',435,332,44,honey,'m');
        board(['A','E'],['B'],1,'Original table',go(.56,.65));
        focus(1.5,0,1,2,pink,go(.63,.72));
        layer(go(.64,.725),()=>{txt('yes',1023,317,31,mint);txt('no',1023,412,31,pink)});
        layer(go(.765,.855),()=>{
          txt('Squared direct length = 1',330,541,33,honey,'',527);say('A and E disagree here.',541,pink);
        });
      });
    }
  }
