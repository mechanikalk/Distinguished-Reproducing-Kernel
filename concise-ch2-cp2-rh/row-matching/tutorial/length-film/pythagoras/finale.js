  // Scenes 10–11. In the example X = (3/5,0), Y = (0,4/5).
  // K = (0,5/4) detects Y and S. The common test of S and E is T = (1,1/2).
  if(k>=32 && k<=39){
    const L=300,ox=145,oy=523,ex=ox+L,gy=oy-L,
          xx=ox+.6*L,sy=oy-.8*L,ty=oy-.5*L,ky=oy-1.25*L;
    function spot(x,y,name,col,dx=0,dy=32,sz=31){
      circlePoint(x,y,name,col,dy,dx,sz)
    }
    function trace(x,y,X,Y,u,col=mint,w=16){
      if(u<=0||u>=1)return;
      const a=mix(x,X,u),b=mix(y,Y,u);
      layer(Math.sin(pi*u),()=>{glow(a,b,3*w,col,.55);circ(a,b,.55*w,ink,true)})
    }
    function lines(){
      lin(ox-44,oy,ox+L+86,oy,edge,2);lin(ox,oy+30,ox,oy-1.3*L,edge,2)
    }
    function corner(x,y,r=17){
      lin(x-r,y,x-r,y-r,dim,1.8);lin(x-r,y-r,x,y-r,dim,1.8)
    }
    function diagram(a=.6*L,b=.8*L,h=0,v=0,names=1){
      const x=ox+a,y=oy-b;
      lines();
      lin(ox,y,x,y,edge,2,1,true);lin(ox,oy,ox,y,lav,2.5,1,true);
      layer(h,()=>lin(x,oy+14,x,y-21,honey,3,1,true));
      layer(v,()=>lin(ox-18,y,x+20,y,lav,3,1,true));
      lin(ox,oy,x,oy,honey,5);lin(x,oy,x,y,lav,5);lin(ox,oy,x,y,mint,4.2);corner(x,oy);
      spot(ox,oy,'O',dim,-16,31,27);
      layer(names,()=>{spot(x,oy,'X',honey);spot(ox,y,'Y',lav,-35,0);spot(x,y,'S',mint,21,-24,34)})
    }
    function pathOfT(u){
      if(!u)return;
      lin(ox,oy,ex+72,ty-36,sea,2.6,u);
      layer(smooth((u-.66)/.34),()=>{
        lin(ex,oy,ex,ty,edge,1.9,1,true);
        spot(ex,ty,'T',sea,29,25)
      })
    }
    const cells=[694,890,1086],cc=[honey,lav,mint];
    function row(y,u=1,v=1,w=1,alpha=1){
      layer(alpha,()=>{
        lin(595,y-50,1185,y-50,edge,1.6);
        lin(595,y-118,595,y+62,edge,1.6);
        txt('S',553,y,41,mint,'mi');
        for(let i=0;i<3;i++){
          const x=cells[i],r=[u,v,w][i];
          txt(['X','Y','S'][i],x,y-87,40,cc[i],'mi');
          layer(r,()=>{
            frame(x,y,152,86,cc[i],.065);
            txt(['N(X)','N(Y)','N(S)'][i],x,y,39,cc[i],'m')
          })
        }
      })
    }
    function equalities(y,co,s){
      txt(s,832,y,40,co,'m');dot(1002,y,1,15)
    }
    function identity(y,a=1,b=1,q=1,letters=false){
      const vals=letters?['a²','b²','c²']:['N(X)','N(Y)','N(S)'];
      for(let i=0;i<3;i++){
        layer([a,b,q][i],()=>{
          if(i)txt(i===1?'+':'=',cells[i]-98,y,46,ink,'m');
          txt(vals[i],cells[i],y,letters?72:43,cc[i],letters?'mi':'m')
        })
      }
    }
    if(k===32){
      title('Must the two steps be equal?');
      const a=L*(.5+.30*go(.151,.254)-.20*go(.39,.495)),
            b=L*(.5+.30*go(.245,.363)),
            h=go(.48,.57),v=go(.625,.72);
      diagram(a,b,h*(1-v),v*(1-go(.77,.87)),go(.26,.38));
      trace(ox+a,oy,ox+a,oy-b,go(.50,.61),honey);
      trace(ox,oy-b,ox+a,oy-b,go(.64,.77),lav);
      layer(go(.30,.445),()=>txt('S  =  X + Y',890,191,51,ink,'m'));
      row(409,h,v,0,go(.39,.5));
      layer(go(.415,.51),()=>txt('N gives the squared length.',890,254,26,dim));
      layer(go(.39,.5),()=>txt('?',1086,409,41,mint,'m'));
      layer(go(.49,.61),()=>txt('X and S agree horizontally',890,514,28,honey,''));
      layer(go(.64,.78),()=>txt('Y and S agree vertically',890,567,28,lav,''));
      layer(go(.81,.95),()=>frame(792,409,366,112,mint,.015))
    }else if(k===33){
      title('Can S and E still share a test?');
      const borrow=go(.14,.27),vert=go(.33,.425),both=go(.445,.51),
            fade=go(.728,.795),meet=go(.777,.9);
      diagram(.6*L,.8*L,0,both*(1-fade));
      spot(ex,oy,'E',ink);spot(ox,gy,'G',ink,-35,0);
      layer(borrow*(1-fade),()=>{
        arrow(ox+23,sy-5,ox+23,gy+5,lav,go(.16,.26),2.2);
        layer(vert,()=>{spot(ox,ky,'K',lav,-35,0);txt('Vertical test',ox+116,ky,25,lav,'b')})
      });
      layer(1-fade,()=>{
        txt('G says yes to itself',863,168,30,dim,'');
        equalities(241,ink,'Q(G, G)');
        layer(borrow,()=>equalities(324,lav,'R(Y, G)'));
        layer(vert,()=>equalities(407,lav,'Q(Y, K)'));
        layer(both,()=>equalities(490,mint,'Q(S, K)'));
        layer(both,()=>frame(1002,448.5,64,151,lav,.045));
        layer(go(.55,.65),()=>txt('S lies off the horizontal.',863,577,31,dim,''))
      });
      layer(fade,()=>{
        pathOfT(meet);
        txt('S lies off the horizontal.',868,188,34,ink,'m');
        layer(meet,()=>equalities(310,mint,'Q(S, T)'));
        layer(go(.8,.91),()=>equalities(402,ink,'Q(E, T)'));
        layer(go(.84,.93),()=>{
          frame(1002,356,65,160,sea,.07);
          txt('T is a shared test.',863,528,36,sea,'b')
        })
      })
    }
    if(k===34 || k===35){
      const finish=k===35, switchRow=finish?go(.535,.645):0;
      layer(1-smooth(2*switchRow),()=>{
        title(finish?'Two copies on the same axis':'Copy a reading to the shared axis');
        const erase=finish?1:go(.025,.135),e=finish?1:go(.15,.27),
              f=finish?1:go(.44,.561),v=finish?1:go(.62,.757),
              b=finish?go(.286,.391):0,w=finish?go(.36,.464):0;
        layer(1-erase,()=>{diagram();spot(ox,gy,'G',ink,-35,0)});
        layer(erase,()=>{lines();spot(ox,oy,'O',dim,-16,31,27);spot(xx,sy,'S',mint,0,-30)});
        spot(ex,oy,'E',ink);pathOfT(1);
        const into=finish?1:go(.42,.5);
        layer(1-into,()=>{
          txt('A shared yes in column E',886,202,32,dim,'');
          layer(e,()=>equalities(310,ink,'Q(E, E)'));
          layer(go(.24,.345),()=>equalities(404,sea,'Q(T, E)'));
          layer(go(.32,.405),()=>frame(1002,357,64,164,sea))
        });
        layer(into,()=>{
          txt('Borrowed rows',885,178,32,dim,'b');
          txt(finish?'p and q are the two squared lengths.':'p marks the reading on the unit axis.',885,448,24,dim);
          lin(639,221,1131,221,edge,2);
          for(let i=0;i<2;i++){
            const value=i?.64:.36,col=i?lav:honey,t0=i?b:f,t1=i?w:v,
                  x=ox+L*value,y=oy-.5*L*value,z=i?'q':'p',g=i?'v':'u',
                  xx=finish?mix(885,749,b)+272*i:885;
            layer(t0,()=>{
              spot(x,oy,z,col,0,33,32);
              txt('E',xx-70,295,39,ink,'mi');arrow(xx-33,295,xx+33,295,col,t0,2.5);
              txt(z,xx+70,295,42,col,'mi')
            });
            layer(t1,()=>{
              lin(x,oy-9,x,y,col,2,t1,true);trace(x,oy,x,y,t1,col);
              layer(smooth((t1-.5)/.5),()=>spot(x,y,g,col,-9,-27,32));
              txt('T',xx-70,382,39,sea,'mi');arrow(xx-33,382,xx+33,382,col,t1,2.5);
              txt(g,xx+70,382,42,col,'mi')
            })
          }
          if(finish){
            layer(go(.10,.2),()=>txt('S and E agree on T’s axis.',888,499,31,sea,'b',580));
            layer(go(.38,.455),()=>txt('For zero, use O.',888,566,25,dim,''))
          }else{
            layer(go(.75,.87),()=>txt('p and u agree on horizontal tests.',884,507,31,honey,'',566));
            trace(ox,oy,ex,oy,go(.80,.966),honey)
          }
        })
      });
      layer(smooth(2*switchRow-1),()=>{
        title('Add the readings across row S');
        diagram();
        const a=go(.566,.672),b=go(.633,.754),r=go(.715,.82);
        row(330,a,b,r);
        layer(go(.641,.745),()=>txt('S  =  X + Y',890,439,33,dim,'m'));
        identity(548,go(.739,.806),go(.802,.881),go(.878,.966));
      })
    }
    if(k>=36){
      // The exterior normal of each oriented side has exactly the same
      // length as the side. Animate the width of its square along that normal.
      function square(x,y,X,Y,col,u,opacity){
        const U=x-(Y-y)*u,V=y+(X-x)*u,B=X-(Y-y)*u,D=Y+(X-x)*u;
        if(u<=0)return;
        layer(.13*opacity,()=>{
          c.beginPath();c.moveTo(x,y);c.lineTo(X,Y);c.lineTo(B,D);c.lineTo(U,V);
          c.closePath();c.fillStyle=col;c.fill()
        });
        layer(opacity,()=>{
          lin(x,y,U,V,col,2.45);lin(X,Y,B,D,col,2.45);lin(U,V,B,D,col,2.45)
        })
      }
      const start=k===36,say=k===37,test=k===38,back=k===39,
            push=start?go(.035,.30):1,half=back?go(.018,.185):0,
            // Retain a true right angle while independently changing the legs.
            m=say?go(.616,.735)-go(.872,.984):0,
            n=say?go(.730,.865)-go(.880,.984):0,
            example=test?go(.002,.17):back?1:0,
            A=mix(mix(xx-ox,117,push)+42*m+15*example,178,half),
            B=mix(mix(oy-sy,156,push)-48*n+20*example,178,half),
            ox2=mix(mix(ox,276+26*example-A/2,push),343,half),
            oy2=mix(mix(oy,356+B/2,push),538,half),
            ax=ox2+A,by=oy2-B,u=start?go(.38,.51):1,
            v=start?go(.46,.595):1,w=start?go(.55,.69):1,
            unitA=start?go(.133,.203):1,unitB=start?go(.191,.253):1,
            unitC=start?go(.265,.359):1;
      const q1=say?go(.02,.138):test||back?1:0,q2=say?go(.146,.248):test||back?1:0,
            q3=say?go(.267,.413):test||back?1:0;
      const nine=test?go(.208,.309):back?1:0,sixteen=test?go(.285,.38):back?1:0,
            total=test?go(.405,.525):back?1:0,five=test?go(.853,.935):back?1:0;
      const val3=test?go(.02,.122):back?1:0,val4=test?go(.099,.198):back?1:0,
            ask=test?go(.615,.8):back?1:0;
      const away=1-smooth(half*4);
      if(start)layer(1-go(.03,.16),()=>{
        title('Add the readings across row S');
        lines();lin(ox,sy,xx,sy,edge,2,1,true);lin(ox,oy,ox,sy,lav,2.5,1,true);
        spot(ox,oy,'O',dim,-16,31,27);spot(xx,oy,'X',honey);spot(ox,sy,'Y',lav,-35,0);
        spot(xx,sy,'S',mint,21,-24,34);
        identity(548);txt('S  =  X + Y',890,439,33,dim,'m')
      });
      square(ox2,oy2,ax,oy2,honey,u,away);
      square(ax,oy2,ax,by,lav,v,away);
      square(ax,by,ox2,oy2,mint,w,1);
      if(test||back){
        // Each tile of the 3,4,5 example has side one unit.
        function tile(x,y,X,Y,col,count,tick){
          const dx=X-x,dy=Y-y;
          layer(.29*tick*away,()=>{
            for(let i=1;i<count;i++){
              const a=i/count;
              lin(x+a*dx,y+a*dy,x+a*dx-dy,y+a*dy+dx,col,1.35,tick);
              lin(x-a*dy,y+a*dx,X-a*dy,Y+a*dx,col,1.35,tick)
            }
          })
        }
        tile(ox2,oy2,ax,oy2,honey,3,nine);
        tile(ax,oy2,ax,by,lav,4,sixteen);
        tile(ax,by,ox2,oy2,mint,5,total)
      }
      lin(ox2,oy2,ax,oy2,honey,5);lin(ax,oy2,ax,by,lav,5);
      lin(ox2,oy2,ax,by,mint,5);corner(ax,oy2,15);
      const area=(x,y,letter,val,col,g,amount,sz=37)=>{
        layer(g*(1-amount)*away,()=>txt(letter,x,y,sz,col,'mi'));
        layer(amount*away,()=>txt(val,x,y,sz,col,'m'))
      };
      // The labels along the sides and the values inside their squares
      // remain distinct as the diagram is resized.
      area(ox2+A*.5,oy2+A*.536,'a²','9',honey,q1,nine);
      area(ax+B*.53,oy2-B*.5,'b²','16',lav,q2,sixteen);
      area((ox2+ax-B)/2,(oy2+by-A)/2,'c²','25',mint,q3,total,42);
      const tag=(x,y,letter,num,col,normal,amount,nx,ny)=>{
        layer(normal*(1-amount)*away,()=>txt(letter,x,y,31,col,'mi'));
        layer(amount*away,()=>txt(num,nx,ny,29,col,'m'))
      };
      tag(ox2+A*.5,oy2+19,'a','3',honey,unitA,val3,ox2+A*.62,oy2-23);
      tag(ax+20,oy2-B*.5,'b','4',lav,unitB,val4,ax-19,oy2-B*.59);
      const hyp=Math.hypot(A,B);
      tag(ox2+A/2-22*B/hyp,oy2-B/2-22*A/hyp,'c',five>.5?'5':'?',mint,unitC,ask,ox2+A*.559,oy2-B*.40);
      function correspondingSquare(i,tick){
        const x=cells[i],side=[60,80,100][i],y=491-side/2;
        layer(tick,()=>{
          lin(x,391,x,y-12,cc[i],2.5,tick);
          square(x-side/2,y,x+side/2,y,cc[i],1,1);
          lin(x-side/2,y,x+side/2,y,cc[i],2.45);
          txt(['a','b','c'][i],x,491+side/2+21,33,cc[i],'mi')
        })
      }
      if(start){
        layer(go(.138,.218),()=>title('A square on each side'));
        row(330);
        for(let i=0;i<3;i++){
          const tick=go(.674+.084*i,.76+.084*i);
          correspondingSquare(i,tick)
        }
        layer(go(.505,.637),()=>txt('Squared lengths',891,163,29,dim,'b'))
      }else if(say){
        const sum=go(.406,.538);
        layer(1-sum,()=>title('A square on each side'));
        layer(go(.525,.61),()=>title('The Pythagorean theorem'));
        row(mix(330,279,sum));
        layer(1-go(.18,.44),()=>txt('Squared lengths',891,163,29,dim,'b'));
        correspondingSquare(0,1-go(0,.06));
        correspondingSquare(1,1-go(.12,.185));
        correspondingSquare(2,1-go(.24,.31));
        identity(mix(483,425,sum),q1,q2,q3,true);
        layer(go(.688,.785),()=>txt('The angle stays at 90°.',892,547,32,dim,''))
      }else if(test){
        title('Three across, four up');
        identity(202,1,1,1,true);
        layer(go(.05,.165),()=>lin(590,275,1190,275,edge,2));
        for(let i=0;i<3;i++){
          const alpha=[nine,sixteen,total][i];
          layer(alpha,()=>{
            if(i)txt(i===1?'+':'=',cells[i]-98,353,46,ink,'m');
            txt(['9','16','25'][i],cells[i],353,59,cc[i],'m')
          })
        }
        layer(total,()=>{lin(590,428,1190,428,edge,2);txt('Squared direct length',747,482,29,dim,'',304);txt('25',1086,482,41,mint,'m')});
        layer(ask,()=>{txt('Direct length',747,556,29,ink,'');txt(five>.5?'5':'?',1086,556,46,ink,'m')})
      }else{
        layer(go(.09,.16),()=>title('The two half-steps'));
        const walk=go(.127,.224),direct=go(.265,.4),areaHalf=go(.465,.595),
              theorem=go(.675,.836);
        layer(smooth(half*2-1),()=>{
          spot(ox2,oy2,'O',dim,-18,31);spot(ax,oy2,'A',honey,10,32);spot(ax,by,'C',mint,34,-6);
          txt('½',ox2+A*.5,oy2+31,37,honey,'m');txt('½',ax+31,oy2-B*.5,37,lav,'m');
          trace(ox2,oy2,ax,oy2,go(.088,.163),honey);trace(ax,oy2,ax,by,go(.163,.24),lav);
          trace(ox2,oy2,ax,by,go(.244,.387),mint);
          layer(direct,()=>{
            c.save();c.translate((ox2+ax)*.5,(oy2+by)*.5);
            c.rotate(Math.atan2(-B,A));txt('≈ 0.707',0,-24,31,mint,'m');c.restore()
          });
          layer(areaHalf,()=>txt('0.5',ox2,by,56,ink,'m'));
          for(let i=0;i<3;i++)layer([walk,direct,areaHalf][i],()=>{
            const yy=180+99*i;
            txt(['The walk','Direct length','Squared direct length'][i],657,yy,28,i===2?mint:dim,'bl',302);
            txt(['1','≈ 0.707','0.5'][i],1102,yy,43,i===2?mint:ink,'m');
            txt(['unit','units','square units'][i],1102,yy+43,23,dim,'')
          });
          layer(theorem,()=>{
            lin(645,468,1187,468,edge,2);
            identity(555,1,1,1,true)
          })
        })
      }
    }
  }
