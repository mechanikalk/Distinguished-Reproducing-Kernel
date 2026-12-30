  // Scenes 5–6. Lengths travel with the edges. Squared lengths live inside
  // the squares or in the comparison tables. One half-step spans L pixels.
  if(k>=8 && k<=15){
    const place=(x,y,s,col,dx,dy,r=29)=>circlePoint(x,y,s,col,dy,dx,r);
    function walk(x,y,X,Y,u,co,width=5){
      if(u<.003)return;
      const tx=mix(x,X,u),ty=mix(y,Y,u),v=Math.hypot(X-x,Y-y);
      lin(x,y,X,Y,co,width,u);
      if(u>.43){
        const f=clamp((u-.43)/.13),at=mix(.33,.57,f),a=Math.atan2(Y-y,X-x);
        layer(f,()=>{for(const b of [a+.60,a-.60]){
          const ax=mix(x,X,at),ay=mix(y,Y,at),s=Math.min(17,v*.105);
          lin(ax,ay,ax-s*Math.cos(b),ay-s*Math.sin(b),co,width*.88)
        }})
      }
      if(u<1)dot(tx,ty,1,7,co)
    }
    function edgeValue(x,y,X,Y,msg,col,offset,size,lim){
      c.save();c.translate((x+X)/2,(y+Y)/2);c.rotate(Math.atan2(Y-y,X-x));
      txt(msg,0,offset,size,col,'m',lim);c.restore()
    }
    // The outward normal is the actual side vector rotated by 90 degrees.
    function square(x,y,X,Y,u,col,fill=.14){
      if(u<.001)return;
      const v=(Y-y)*u,w=(x-X)*u;
      layer(fill,()=>{
        c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.lineTo(X+v,Y+w);c.lineTo(x+v,y+w);c.closePath();c.fillStyle=col;c.fill()
      });
      lin(x,y,x+v,y+w,col,2.5);lin(X,Y,X+v,Y+w,col,2.5);lin(x+v,y+w,X+v,Y+w,col,2.5)
    }
    function steps(x,y,L,opt={}){
      const ax=x+L,cy=y-L,h=opt.h??1,v=opt.v??1,diag=opt.diag??1,
        legs=opt.legs??1,labels=opt.labels??1,sz=opt.sz??30,halves=opt.halves??0;
      layer(legs,()=>{
        walk(x,y,ax,y,h,honey);walk(ax,y,ax,cy,v,lav);
        layer(v,()=>{const a=L*.105;
          lin(ax-a,y,ax-a,y-a,dim,1.5);lin(ax-a,y-a,ax,y-a,dim,1.5)})
      });
      layer(halves,()=>{
        layer(h,()=>txt('½',x+L*.5,y+sz,sz*1.16,honey,'m'));
        layer(v,()=>txt('½',ax+sz*1.02,y-L*.5,sz*1.16,lav,'m'))
      });
      lin(x,y,ax,cy,mint,5,diag);
      if(diag>0&&diag<1)dot(x+L*diag,y-L*diag,1,7,mint);
      layer(labels,()=>{
        place(x,y,'O',dim,-sz*.55,sz*1.1,sz);
        layer(smooth((h-.86)/.14),()=>place(ax,y,'A',honey,sz*.32,sz*1.1,sz));
        layer(smooth((v-.86)/.14),()=>place(ax,cy,'C',mint,opt.cx??sz*1.04,opt.cy??-sz*.20,sz))
      })
    }
    function segmentSweep(x,y,X,Y,u,col){
      if(u<=0||u>=1)return;
      layer(Math.sin(u*pi),()=>{
        const a=mix(x,X,u),b=mix(y,Y,u);
        glow(a,b,52,col,.50);circ(a,b,7,ink,true)
      })
    }
    function pairedRows(x,y,first,second,both=1){
      for(let i=0;i<2;i++)layer(i?second:first,()=>{
        const yy=y+98*i,co=i?honey:mint;
        txt(i?'(E, A)':'(C, C)',x-126,yy,39,co,'m');
        arrow(x-35,yy,x+40,yy,dim,1,2.4);
        txt(i?'(B, A)':'(J, C)',x+127,yy,39,ink,'m');
        dot(x+230,yy,1,16)
      });
      layer(both,()=>frame(x+230,y+49,62,161,mint))
    }
    function doubleBoard(x,y,L,u=1,v=1,w=1){
      const ex=x+2*L,ay=y-L,jy=y-2*L,bx=x+4*L;
      layer(u,()=>{
        ring(x,y,2*L,.8);
        lin(x-2*L-10,y,bx+20,y,edge,1.7);
        lin(x,y+2*L+7,x,jy-28,edge,1.7);
        place(x,jy,'G',mint,-29,-3,25);
        place(ex,y,'E',mint,0,33,26)
      });
      layer(v,()=>{
        lin(x-38,jy,ex+45,jy,dim,1.6,1,true);
        lin(ex,y+42,ex,jy-30,dim,1.6,1,true);
        lin(x+L,ay,ex,jy,mint,2.3,v,true);
        place(x+L+L*v,ay-L*v,v>.95?'J':'',sea,28,-17,28)
      });
      layer(w,()=>{
        lin(ex,y,bx,y,sea,2.3,w,true);
        place(ex+2*L*w,y,w>.94?'B':'',sea,0,33,27)
      })
    }
    if(k===8){
      const x=215,y=482,L=232,h=go(.025,.195),v=go(.205,.385),
        how=go(.41,.47),one=go(.54,.62),diag=go(.68,.825);
      title('How far did we walk?');
      lin(x-68,y,x+L+95,y,edge,1.7);
      lin(x+L,y,x+L,y-L-55,edge,1.7,v);
      steps(x,y,L,{h,v,diag,halves:1,sz:36});
      layer(diag,()=>edgeValue(x,y,x+L,y-L,'?',mint,-37,54,120));
      layer(how,()=>txt('Around the corner',907,209,29,dim,'b'));
      layer(one,()=>{
        txt('1 unit',907,284,61,ink,'m');
        segmentSweep(x,y,x+L,y,go(.49,.58),honey);segmentSweep(x+L,y,x+L,y-L,go(.58,.67),lav)
      });
      layer(diag,()=>{
        lin(708,358,1106,358,edge,2,diag);
        txt('Straight across',907,416,29,mint,'b');
        txt('OC  =  ?',907,497,54,mint,'m')
      })
    }else if(k===9){
      const zoom=go(.01,.145),x=mix(215,211,zoom),y=mix(482,359,zoom),L=mix(232,95,zoom);
      const j=go(.19,.34),b=go(.63,.78),s=go(.39,.48),r=go(.78,.89),both=go(.89,.96);
      layer(1-go(.01,.066),()=>title('How far did we walk?'));
      layer(go(.07,.145),()=>title('Ask the doubling table'));
      doubleBoard(x,y,L,smooth((zoom-.86)/.14),j,b);
      steps(x,y,L,{halves:1-zoom,sz:mix(36,25,zoom),cx:mix(37,25,zoom),cy:mix(-7,12,zoom)});
      layer(zoom,()=>{
        txt('Double',779,189,29,honey,'b');
        txt('Original',1032,189,29,dim,'b');
        lin(681,222,1178,222,edge,2);
        pairedRows(905,293,s,r,both);
        layer(both,()=>{txt('One shared yes fixes the table.',924,530,30,ink,'',536)})
      })
    }else if(k===10){
      const focus=go(.46,.61),squareUp=go(.60,.80),power=go(.68,.73),num=go(.825,.915);
      const x=mix(211,343,focus),y=mix(359,538,focus),L=mix(95,178,focus);
      layer(1-go(.46,.533),()=>{
        title('Ask the doubling table');
        doubleBoard(211,359,95);
        txt('Double',779,189,29,honey,'b');txt('Original',1032,189,29,dim,'b');
        lin(681,222,1178,222,edge,2);pairedRows(905,293,1,1);
        layer(1-go(.28,.33),()=>{txt('One shared yes fixes the table.',924,530,30,ink,'',536);
          for(let i=0;i<2;i++)circ(1135,293+98*i,22+4*Math.sin(3*p*pi),mint,false,2)});
        layer(go(.33,.41),()=>{frame(779,391,154,70,honey);
          txt('A is the halfway mark.',924,530,30,honey,'')})
      });
      layer(go(.54,.61),()=>title('What does the half measure?'));
      square(x,y,x+L,y-L,squareUp,mint);
      steps(x,y,L,{sz:mix(25,31,focus),legs:1-squareUp*.58,cx:mix(25,34,focus),cy:mix(12,-6,focus)});
      layer(focus,()=>{
        layer(1-power,()=>txt('Direct segment',905,201,28,dim,'b'));
        layer(1-power,()=>txt('OC',894,281,63,mint,'m'));
        layer(power,()=>{
          txt('OC²',905,281,63,mint,'m');
          lin(702,345,1108,345,edge,2);
          txt('Squared direct length',905,402,30,ink,'b')
        })
      });
      layer(num,()=>{
        txt('0.5',x,y-L,56,ink,'m');txt('0.5',905,481,66,mint,'m');
        txt('square units',905,549,28,dim,'')
      })
    }else if(k===11){
      const side=go(.16,.30),header=go(.01,.08);
      const root=(x,y,sz)=>{
        // Draw the radical explicitly, including the bar over the radicand.
        txt('OC  =',x-sz*1.38,y,sz,ink,'m');
        txt('0.5',x+sz*1.50,y,sz,ink,'m');
        const pts=[[.08,.01],[.23,-.07],[.45,.41],[.71,-.58],[2.36,-.58]];
        for(let i=1;i<pts.length;i++)lin(x+sz*pts[i-1][0],y+sz*pts[i-1][1],x+sz*pts[i][0],y+sz*pts[i][1],ink,sz*.046)
      };
      layer(1-go(.49,.54),()=>{
        layer(1-header,()=>title('What does the half measure?'));
        layer(go(.08,.14),()=>title('How long is the side?'));
        const x=343,y=538,L=178;
        square(x,y,x+L,y-L,1,mint);
        steps(x,y,L,{sz:31,legs:.42,cx:34,cy:-6});
        txt('0.5',x,y-L,56,ink,'m');
        segmentSweep(x,y,x+L,y-L,go(.03,.19),mint);
        layer(1-header,()=>{
          txt('OC²',905,281,63,mint,'m');lin(702,345,1108,345,edge,2);
          txt('Squared direct length',905,402,30,ink,'b');
          txt('0.5',905,481,66,mint,'m');txt('square units',905,549,28,dim,'')
        });
        layer(go(.08,.14),()=>{
          txt('OC²  =  0.5',905,218,45,dim,'m');
          layer(side,()=>{lin(693,282,1117,282,edge,2);root(911,362,51)});
          layer(go(.34,.42),()=>{
            txt('OC  ≈  0.707',905,479,49,mint,'m');
            edgeValue(x,y,x+L,y-L,'≈ 0.707',mint,27,28,146)
          })
        })
      });
      layer(go(.535,.58),()=>{
        title('Two routes and one square');
        lin(436,155,436,580,edge,1.4);lin(831,155,831,580,edge,1.4);
        const L=111;
        const block=(x,heading,formula,caption,q,co)=>{
          txt(heading,x,164,29,ink,'b',340);
          layer(q,()=>{
            txt(formula,x,489,38,co,'m',335);
            txt(caption,x,548,25,dim,'',330)
          })
        };
        const a=go(.57,.63),b=go(.68,.76),z=go(.82,.91);
        block(228,'The walk','OA + AC  =  1','1 unit',a,ink);
        block(634,'Direct length','OC  ≈  0.707','About 0.707 units',b,mint);
        block(1031,'Squared direct length','OC²  =  0.5','Exactly 0.5 square units',z,mint);
        steps(170,376,L,{diag:0,halves:1,sz:24});
        segmentSweep(170,376,281,376,go(.55,.605),honey);segmentSweep(281,376,281,265,go(.605,.66),lav);
        steps(579,376,L,{sz:24,legs:.4});
        segmentSweep(579,376,690,265,go(.67,.76),mint);
        layer(b,()=>edgeValue(579,376,690,265,'≈ 0.707',mint,-22,24,128));
        square(1031,424,1142,313,1,mint);
        steps(1031,424,L,{sz:24,legs:.4});
        layer(z,()=>txt('0.5',1031,313,38,ink,'m'))
      })
    }else if(k===12){
      const x=192,y=499,L=246,ax=x+L,cy=y-L,slide=go(.015,.265),retrace=go(.48,.73);
      title('Can we predict the shortcut?');
      steps(x,y,L,{legs:1,sz:33,diag:1});
      layer(go(.01,.05),()=>{
        const vx=ax-L*slide;
        layer(slide,()=>lin(x,cy,ax,cy,edge,2,1,true));
        walk(vx,y,vx,cy,1,lav,5);
        layer(go(.27,.35),()=>place(x,cy,'Y',lav,-29,-8,33));
        layer(go(.41,.46)*(1-go(.735,.79)),()=>walk(x+L*retrace,y,x+L*retrace,cy,1,lav,3));
        layer(1-slide,()=>circ(vx,cy,19,lav,false,2))
      });
      layer(go(.24,.38),()=>{
        txt('Copy the upward step',883,212,29,dim,'b');
        txt('OY',775,309,47,lav,'m');arrow(831,309,925,309,lav,retrace);
        layer(go(.57,.7),()=>txt('AC',987,309,47,lav,'m'))
      });
      layer(go(.74,.805),()=>{
        lin(652,391,1116,391,edge,2);
        txt('A',748,480,63,honey,'mi');txt('+',807,480,50,ink,'m');txt('Y',865,480,63,lav,'mi');
        layer(go(.846,.905),()=>{txt('=',924,480,53,ink,'m');txt('C',996,480,63,mint,'mi')});
        segmentSweep(x,y,ax,y,go(.74,.815),honey);segmentSweep(ax,y,ax,cy,go(.815,.88),lav);
        segmentSweep(x,y,ax,cy,go(.88,.96),mint)
      })
    }else if(k===13){
      const x=130,y=548,L=89;
      const a=go(.155,.28),v=go(.30,.43),parent=go(.485,.61),answer=go(.68,.76);
      title('Measure each step on its own');
      lin(x-16,y,x+4*L+32,y,edge,2);lin(x,y+14,x,y-4*L-36,edge,2);
      layer(.5,()=>circ(x,y,2*L,edge,false,2,.25,-pi/2));
      place(x,y,'O',dim,-22,29,26);
      const row=(i,u,nm,borrowed,co)=>{
        const yy=250+i*103;
        layer(u,()=>{
          txt(nm,712,yy,37,co,'m');arrow(805,yy,892,yy,dim,u,2.25);
          txt(borrowed,973,yy,37,ink,'m');
          dot(1123,yy,1,16)
        })
      };
      layer(go(.075,.18),()=>{
        txt('Quadruple',712,163,27,dim,'b');txt('Borrowed row',973,163,27,dim,'b');
        lin(613,203,1173,203,edge,2)
      });
      lin(x,y,x+L,y,honey,5);walk(x,y,x,y-L,1,lav);
      place(x+L,y,'A',honey,6,31,25);place(x,y-L,'Y',lav,-32,0,26);
      place(x+2*L,y,'E',mint,0,31,26);place(x,y-2*L,'G',mint,-32,0,26);
      layer(a,()=>{
        lin(x+L,y-18,x+4*L,y-18,honey,2,a,true);
        dot(x+L+3*L*a,y-18,1,7,honey);
        layer(go(.25,.31),()=>place(x+4*L,y,'B',sea,0,31,26))
      });
      layer(v,()=>{
        lin(x+18,y-L,x+18,y-4*L,lav,2,v,true);
        dot(x+18,y-L-3*L*v,1,7,lav);
        layer(go(.395,.47),()=>place(x,y-4*L,'2G',sea,-38,0,27))
      });
      layer(parent,()=>{place(x+L*.5,y,'P',pink,0,31,26);circ(x+L*.5,y,17,pink,false,2.3)});
      row(0,go(.24,.315),'(A, A)','B',honey);
      row(1,go(.375,.455),'(Y, Y)','2G',lav);
      row(2,go(.51,.61),'(E, P)','4E',pink);
      layer(answer,()=>{
        frame(1123,353,64,276,mint);
        txt('Both steps match P.',890,564,33,ink,'m')
      });
      layer(go(.78,.88),()=>txt('P  =  ¼ E',366,371,44,pink,'m'))
    }else if(k===14){
      title('Three separate measurements');
      const L=142,y=427;
      const measures=['OA²','AC²','OC²'],xs=[222,640,1058],co=[honey,lav,mint],vals=['0.25','0.25','0.5'];
      const u=[go(.08,.203),go(.225,.345),go(.365,.49)];
      for(let i=0;i<3;i++){
        const col=co[i],x=xs[i],r=u[i];
        if(i===0){
          walk(x-L*.5,y,x+L*.5,y,1,col);
          square(x-L*.5,y,x+L*.5,y,r,col);
          place(x-L*.5,y,'O',dim,-16,28,26);place(x+L*.5,y,'A',col,17,28,26)
        }else if(i===1){
          walk(x+L*.5,y,x+L*.5,y-L,1,col);
          square(x+L*.5,y,x+L*.5,y-L,r,col);
          place(x+L*.5,y,'A',honey,22,14,26);place(x+L*.5,y-L,'C',mint,22,-4,26)
        }else{
          const oy=y+4;
          steps(x,oy,L,{sz:23,legs:.5,diag:1});
          square(x,oy,x+L,oy-L,r,col)
        }
        layer(smooth((r-.65)/.35),()=>{
          txt(vals[i],x,i===2?y+4-L:y-L*.5,44,col,'m');
          txt(measures[i],x,527,40,ink,'m')
        })
      }
      const q=go(.61,.74);
      layer(q,()=>{
        txt('Do the first two always add to the third?',640,588,29,dim,'b',1100);
        lin(160,557,702,557,dim,2.25,q);lin(997,557,1119,557,mint,2.25,go(.71,.815))
      })
    }else if(k===15){
      title('Same two half-steps');
      const x=209,y=515,L=163,ax=x+L,turn=go(.04,.21),theta=.5*pi*(1-turn);
      const ex=ax+L*Math.cos(theta),ey=y-L*Math.sin(theta);
      const finish=go(.525,.63),compare=go(.7,.825);
      layer(.62*(1-go(.32,.41)),()=>circ(ax,y,L,dim,false,1.5,.25,-pi/2));
      square(x,y,ex,ey,1,mint,.105);
      lin(x,y,ex,ey,mint,4);
      const dy=turn*7;
      walk(x,y+dy,ax,y+dy,1,honey);walk(ax,y+dy,ex,ey+dy,1,lav);
      place(x,y+dy,'O',dim,-12,32,29);place(ax,y+dy,'A',honey,4,32,29);
      txt('½',x+L*.5,y+dy+30,31,honey,'m');
      txt('½',(ax+ex)*.5+26*Math.sin(theta),(y+ey)*.5+dy+30*Math.cos(theta),31,lav,'m');
      layer(1-go(.03,.068),()=>place(ex,ey,'C',mint,25,-4,29));
      layer(go(.345,.46),()=>place(ex,ey+dy,'E',mint,22,25,29));
      layer(1-go(.04,.076),()=>txt('0.5',x,y-L,48,mint,'m'));
      layer(finish,()=>txt('1',ax,y-L,79,mint,'m'));
      layer(go(.19,.29),()=>{
        txt('Step squares',900,163,27,dim,'b');
        txt('0.25',819,227,42,honey,'m');txt('0.25',980,227,42,lav,'m');
        lin(622,292,1175,292,edge,2)
      });
      layer(finish,()=>{
        txt('Straight',758,350,28,dim,'l');txt('OE²  =  1',1067,350,39,mint,'m');
        lin(627,352,679,352,honey,3);lin(679,352,731,352,lav,3)
      });
      layer(compare,()=>{
        txt('Right angle',758,436,28,dim,'l');txt('OC²  =  0.5',1067,436,39,ink,'m');
        lin(653,462,705,462,honey,3);lin(705,462,705,410,lav,3);lin(653,462,705,410,mint,2);
        txt('What changed?',900,549,40,ink,'m')
      })
    }
  }
