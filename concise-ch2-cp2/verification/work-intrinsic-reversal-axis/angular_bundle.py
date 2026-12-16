#!/usr/bin/env python3
"""Lean import path and AngularRead sources, compressed due to a full disk.

python3 -B angular_bundle.py --show       Print the new Lean sources
python3 -B angular_bundle.py --inventory  List theorem statements
python3 -B angular_bundle.py --replay     Audit in memory
python3 -B angular_bundle.py --unpack     Restore sources here when space permits

ReversalProofs.zip is the earlier read-only ZIP. Replay needs no local Lean objects.
"""
from pathlib import Path
import base64,hashlib,json,lzma,sys,zipfile,re
root=Path(__file__).resolve().parent
prev=root.parent/'work-intrinsic-script-limits'
if len(sys.argv)==1:
    print(str(prev)+':'+(prev/'lean_path.txt').read_text(),end='')
    raise SystemExit
mode=sys.argv[1]
if mode not in ('--show','--inventory','--replay','--unpack'):
    raise SystemExit(__doc__)
payload=b"""
{Wp48S^xk9=GL@E0stWa8~^|S5YJf5;FNzP)m;ERh=eBNbpqh@uBDuC_?0!JdEq8nvhqs2o$@plk0vddm{HEkQvlL9T~5VK6s%#X
!Mf{Glx?CIOtM+acOfsMpB=L~iLDq=qzJeVkK_sFfA#$s*pQoVQw8EjS|~(5f)TL`iZ`3&f<{ME&l?ZtiHE<pWg2qYdmgD4<ExAd
gkd2_Ec$S%h-J_GJZeQMt9NH10o=uOvS2e9J^Oy^27ee%EANh=R!<<+{G#K$(+2Y#*ZHI<H^q2a=ulD_9n3V$Ns9v%p1e3HJ&s}R
JT7=SD9EGzYJdhr#J%Z?(XV@ISV`-A<3DSRo0<}1%FC84nS4$a>I9|e1*=nXHz;b{4w)FbOf@PJ`FR$vPib!1MUj8!3!Nh(cZ51e
<Db@fB4`0aKWb()AwTagela<q(Ng?1T`oRWo!L_!VND!RyEmT2ORB?BPMcS1;?W_oLqQ%2j8dhq3XtvvLkkTIzL`q-Dr~E!mlz~$
?$NX8Gb)~+!;P)u94%J~5$8NUs7eIV{pUl>Wsn1oh8jmt)Kj#u=d`3X-u_@0EhTr$5Y6iUNWZML@)nN(95SvAc*9KfK~QjhyT~li
w;_MqbwDM2sQ;YTV^J%*@^?b(in|L7^g{;yQ2`CGh-c#ur9-1JB`4nn+g(9{=HY{N&Eht$Vfabo;`Jh=5OcIge88^1CtE+GwDd=J
P{{-)PGCOQFQdoY-c|RysN$ZIks0Vb5q6;YuP34>@gs9MM81LzU5g+g|9W-g{7s?Br|Er}`j}#f$1QTwNFUV;`3g7H9aM3}tFt;i
H@J=d)K#^MbmaZUgRdIV@o_gVU2bCj0@H5QmX%=GIVC(sDZJTy58)(_As;Nr9?cB-#}2|GxZw?bL5L5_I19JxVu>gbOQEg`6kgKY
-leYlE^DXxuiYLoW9yocaPnRS!Wm4+@%Pz$>rGQpI+P2-Z_R*LzQFC1A1`jpa0K;6)U1tP_53@-ke~aKr`Ylk`83c6Pf3sdIt&nQ
vR9M`(HZs0@*^iN(+j`%<HaAZ)O1vIbJQwtvMt5W+Q=~%0e=W~Ddo*i8c?2$&T?GEVVu#7?skqBQrWUeFNQA_Chy<egPJsb477ob
IE!{4u7QDUq>lSzszh3!lsAABE@d8;9<(uv%V}SNG{UXf+Lo$DI)vWv;25MeYe(dX)|pwW5JX)ESC}dWVnbo*qcMGjYoLTR)S=^{
jQ0!bcg(xjddJgn(1V1G78Bdn-DKeFsU(=cX@`S;P}AY7?@3NS5_nw-yMyzjEQSV;kVkX=1$<E~r^#H$1KQStz#7=@t8(DK(|XEv
qW-i+=f-HVvTynP=QqLk$7@jE+(`28bIlsPnA6peY@xN(3anw**!`4(nHNlBH&+_D?IexzM7}o5y?8wp_D_(boOMtY{`BCpVUS<a
PgPI|4(Jo|;wIp`jXA5?_SMYe2{Tk+V2#67APx9Rw`Q@dk_x*G>{ryOzdG*i(eDk`NPXpYX=mRNh`6QxS&&UgfERMI3>51(H~N9b
Y1tx{9UDgKXzV;uR+dB{f5iaJPbxRVjw0xbLnpbw&y9`i?kC?Ee4{WywyosHU~I=Wxe^2=N~e+ZqjI!~B8HeZ1oGXa#UJRk({p2O
=Y6BCk3k;z9I2YHz<=BTRr8DrCbX-MuA&#|<(TP)s>QGVai4IM4YF+GGPut~P=9cJnlV7hOWAiGE6^QV9<oXtc&;?4Vh}fRt;fba
KR#|{a?>bd!gq`GT3>J3dZz1mn;f1IUFfdF@|OnH9aJc|$J6BRGUXYmQ|mAuGBuDGp_7k;ecK}pd#pDU6`w#c^mRTeHbs4d?MR`E
4Q^Jp<_iFfiF`nT>Vn=_RR}#Ua=5y<@op>jPxvqI6%=GF=?j0+k7{PE7&#LjiUZr1Ke6_F75!94Mei8pl}s-wa&VY#5clsm?W;WQ
-wgoP&n_B}U*7wG`&H?QP^h?rPS3eKXr7>OAGw<COOo6|l=E#B4Dzp$%`y?ukxys+O}X<GKETnkQhqV}@cVrCB_;r|;7`mMH=B~S
g<DUKI!n|KDgIo~Qbp-DG;kwKZg<p7;O;WFHtk&k$VU~$N<F$(5vjd%$1kFidj(ADX8ga4Tn)IWO<Cz)s@K(p-zfjRyDVR%nE?`g
PLqmU@C0<^^oL)YJXq<vP49!y@bPL3b7eknbn*<RC-lmbX!)#QN9p*xONfq>10Q{}`dPb>G7DL_a}$q*bU8xf)~eQ=h7CTTlz6Jp
AfOlDKH!kFMhOw&+M=m$Xra|fA%P<~WoEWmD*H0G&I#*gYyE(`W=%IO<!j=FggxH`RgHfBen80~H(mW}6=^PL>{Ok{It5IWdYYt6
cYJZdHnT)HO8QxoJkq!rj#e~w2_wC7hc>T4PYvMV+Sd-{E_kWf&$T@Pdi2t|k`%E-p=nH&a)r_}aBr;Bm9GsdN3d<+Bd;2U$XdvR
%R0K0xN5aymKhvHb6*~9LVIaOeq`3?W>5u&!&I|};$$muxZj%dY_8&%4-fon%+JTdzLW2?t0eaVgi<khp)x|(Yya)H<Z7;KZoZ>u
bZp5_qohZEH(U=bsH}mZ8-wxwD`Z<vm36lpO8Zv;0*T>jo#H~c<txp26l(uZT232yZ)H6xjyaXcCGb=Q+s3Tax=y5!{>4_q$JJ|J
1KFfp`aGWl6O4v9&+#)@#7l14gxL5N)s{xO{4(!LF%1NQWztvHu9Dc4yFKU`)rc?+hNP!>A-MMzJWGBOwjEpuo7&_<aH8uZ5RE8%
be5e=yt)~7g8&RYK}|6Po-rwFhl@0s4LGX_H@WgjOOn{IIUkB>gchpiVN<Oc6o#ro<T9Qg6J#Gi4PxCqOC4C~)Lc4TrV6c?VMj*$
<dG{W10Y{bG11*fmKtjd>Z(?G4wU%ufjoI}PwrviKfPkkSpfJCC5}XAgs|rqX0Q&K{U-IAj3=b0V}VS{vQ-MOmNpd4Z2QFciqrL4
Z}UWO7b%2<CCb*2^qH@Dt?ZT?x5a%nK$-2R{AL=(h~)w6lQ~L?j=4U@r$|wZnagjGvd}<mQ-zp-(mn|QN5B|l!+Q=9@lERu7!+kk
AO;rWL-TA%9s*UyDsXbAB8|lFfE)7!o<dHmpw_OsBYxWDqcXhX6T|1YdtC0C>-X`fg0)g;r1ls$%@qiGe!fve#KR*nj_9TL%HsJp
kv|BiV3C2?G8||yP1x=aripSfBzK%-dAi!TZC3QuE(I$|gArE2StCzzTZy?m^D7y&jcFGnzcY7hmS3UvOau3DvEts;(h&``1f2Ky
aj}94p2C={hI3|U#7QJ8ZRgCI!+M6<A|Fa}z4bJ-U0}qCns*JH8>N1AgP#|z`mBF|$kj{-$K;H8so}_=l-RHRGUZOVX0)(N54!=u
0jBcGjlzvQXl_=7%25c*Yvig_i!_cju~wnyH3HXV<F%H-LC+l42+wK!fz9P}14bwJIyeH5rg8p#B#4!mOb%&5kXYH`K$$L}x<`;%
7A`_iD#|aRqu886iiN>EfbL?KR<`n{6LJA6A(P`*SeuHm*39@t<T9lwbT}F`<cYU<h&mz&tnjd#q8z<R54hFcL41fxIc$Dy4Y;mF
()rw~3KWBT8Bt$ez`q)k1~s*E_qJ+e2*4U+5;7u>J6eP-Qq9|o%It+p5Bb8zPQjIV!hw|(Jnsz`TCBbDiCAuuhr%uqk`T0eb4&Vf
xBYu~@&K&0HoiJEh%<}{&?Z-!(DjIoqKeK7T8szW{Ppk}S!4ra&5)EjlCY%J?t2#;GxB;Wf1Nijx}{m}!-@5w84?Pg)=flH>e$8+
>L)H~XuK0&^OP~uz1M7!+y#(|k$l%1q(`xWYr3AX6)c(xInG~Rr8*pL+?C+!u7P&g6SLdvLVAwF^*b2Sg}@EJV<}{UXq%m27`glY
3+A)IL@q#<2PaZbqd|=u%s87Mvew{!KS^v>_TKp&*JyC#C;Lg|Qqcz@adwHRY9*2=`Y{z&ZXlWo3KBy_nnrsZm^f2yx_X1H;QXm|
xw=XbF{{00m6_P|$Eh-NVUKHdT^q@5*buB}3}E22cjY)d0g7%r;+h`cFk+*n3q~!EqJAba4j+niJKdTid;=7nxL)*bviH+cog*^|
^mHqboN^}Fxl9Xd4Z?H@{b<^MHGJ33pm16fd}v_I5{mDrpRbqireF(5L@I?S2e(>nFsvPXhSnV(QSa4+z3BjlfwflZm79(@*>q{G
R67Gb6C*fxTD4Nqd<reMASgHF9n(NJqd?pn1Uv_qrOiPteY4Or_Gx7o1qyTI(5vfZtU~z-;3;dR1BW*Hxi(5&2nzw`kB8163<bdn
Vm5({u9_OqJkRbdiFbTA<oNWg!fd3m&|5NwujQ5YAqxfC6V#jYStPy(!h_X*)gk_@iO$@DF3878xnhHb$Q<UXypN2J{J8Hw__<7S
D-=muY;7AP`_TgtpxiyKFLsS_K$3)_m87AE#?4g6y~v(Pw&|1<XQ7kSzbitBWvS#N&%zHJ-yGalE$A#uAiTJD#W5Rp(%_||hD)O8
UCl48BLQ&pG?Y7f+Qf?J&D6USr2&$m*d7rK{{;56E7@z%#9%;dL+=h!ON{f!*JjlY$$)0Edjxs3HXS=>{J7V+CLsy+?A?7cAj(!P
V*-~`0mD?)Mw{1>PJVSF#CfTerUs)x86B>$U<iFf>3S&M#pQ2&XOgKbm>!-tNmZh0xusB_e*fRTLfqHM6q4UYLqaz#NFWZ=q2AhO
PoxxZjj0BIA@VRmUm`2Z-v~FZbFoCWj^+htD3l6@(6UgQFA6rX$Bb6tE+<0)8uIPT1p+N9CU7WTK-Zx#h$zn)dXGq!Kdyp5Jah;L
omba=S~u~Gxo8-s+nn*OBr(t`cMpp2GSxln_SVvvTVTa_Z-TL|!@h=Azh@=lLh3yxnfR7vk|q468L02-PWAH)9)S?7(rzEe>D`?{
Ib#&nb!X$ZRFW4k{lCvBZaAbA)?wK9O(HPn*v^^xw}4Hr{2MFOxc6yO?*D)#XWcja{3l;b!H?v^Q+BNzY?;URUVxDC(OPqJ>eQF+
8!1`p*$+kXJs~K+Wa&S%3yhp<I?u~HEE!T=PV+9sPqWQo8u!u1F*o=4F&lBB9uU0;;#bm4B_VHTD8l8VW!t4d7uPCHHC^x#{e*h>
GE}&YVuE&<gJEPXlv(VS2}HEw0$e#CGonlFjQf{Y1Bo6MtsMFMnksL?R5T%%kqoA4vpeWKI1PeRFRN%Uy4UoW8QO<kIB?_fH$-F#
M3j9#Ip+~C>^q+SanE}E8iOeJ9>IL^@n(ISySqTpmMdWvF;H~;M9!k8XSy4ZQg_=Y!NIC@uAfRwr2FG=n_t`hm|F^mCZ`jS#${(_
GKBGU9_LiyvI3Et2&7wU_+&4%*mf06bTE#nr2tjWedl*+w;$>_#V2k?CQ8%?Kc#<nL`&6-pnmDAay+Q_>b#`s<*8k#Y0f{wA2Xoz
Hci?XQy_r(#<6qEn4*%!776Ys?eaIks=cuoNr#L{(eLd7oHuyg!|}_vn?4L(4=9_KK?`n5EVXy!y|wAtgG@<w4G}H(xg|0hm^cUC
RnHgU)$W4XLcLhwp|k9QKSYnheVbU=fFtLM#pSP5j=oZPNd50J*`F6`{J@-5o%Lpr3}{8QqzB=rMO1PIr9cF&P=LC`m^KDxnNU8d
*9*%FMH@Q>TSJP<BgZWx-=3A^p<98UrxB-e4&r*RV4;zvcfds=s)It8HPQGch13IkoEsy8pS6w)JXiFBIHxS_bJ8j2PF^8u;k`$f
USPs$w78(8oTU*H6nXb>hj(hePjuU$8<q%%&d6dwOeOY=Z4CwKAsBz-QQ@;0<E#JYX<%O5rnHI$Mi9c0Cs{G9q2F4_U4qf5&d#w3
TYDG%OGtMBIy7fjTG{$RSle_~^_@H-$er%SBVv@J5)Fj_eO<RLeya`@LE4vj^UxA-3dzq^I4LT7w8yO!bT@5}<RBAkj5FOQm9$%j
j*MjcN?%;f`@Ck#?+y|9wK}5?m9i`VZXFxbf$i9Aut&JV?JK^|<u~0PSYRr0cPeqgy2m%(UCB#?uJrhjSe@sU<O8ntm+>{Ifk}i)
RnKfQV9yEZ;pMFEk<Q9c#;w}|)8a?gz@TJtdK@8hbRbPdjH7O=Xd&g?i0Xbf+fL~ML1Cc#0XtDr)KO3~k%Qobf5|0P9~CrwdkRq8
?mFxcP~t^W@4yIsy4K}B13|&y)Uy%*pAY1wuL7fB9&%HX`sN*U$KN;M<>e^NR|$%HAr^VLM(Jf#*Z4!tvztJcOA0%|8m1_GdArNU
&$S`(cvAQe8K?z}dqwiSr!_noIYBR=Sy);(3lnxbOI@`Jpw0y${xHPqehj`dDk+-40Z-$3ixm@VQigR7B5jj7AW59vRECSAjplB@
!<B7u{OePsoahg)*ID`R<LIMk@Z$K6G{rVpdt5HmIP6XP2b@s}O$38{7y>WR*M7$i`icQ2-nb+!Mvq*Z0;jI^sMV3YM#(8MgX)4O
=IsR2lAmw%t9{szeDH+$epwc@Mj&nd#gk9-y~K)TItAQVojKuKy-Mva25NJWOi&t&lD$o5`N+*^Q(k5QxyqD7?Uij<am(QrZOrXJ
LSeyDtbNLIYg%_Tv1k&-XVx6lWyy(K!V}_67M%kCKj#q;L(`mz(~RTE3!=jG$i{l15mV#vh$&E-LCJVFN4~5940JYn^tujJ_Ecwu
Hi@Tac_<ybe24%R8XSb@Xf6vKS3yn)DCHC;Z?$NT?1Ll`O6BEqd-%RD(=L>T>WT-@UXQCm*J9bDSwACDSoXV<oP(;es!)vx#VzJ?
+75ovF6&5KpBQUYmO##q6J1%s3(YS6HKyq_uF!;r3*&f?*x7O0iELu$VLtJe6RFJ!I<hi$;*?!q&fA*Ezrl7f5`n1dW)H&AX;JCD
ca!cVCdf9fY|@VfGtYNCJ%ik$fg46ySIq(cSN$neNd~%QnjWECBa+~Ms@393zSxS(XnJb?;=KMn=)dJ*Ma~|?>%9DC!5md4H(gvm
Vx5-VvI_cN54T0u01Hl3qgTPRZE&d0+8CBMh?Xo$bGiZCnBZTYZ$}XA1&au8)cdIVx;We=lgy!?BN^Lm88=-ADgjg0$o3_$0f>G#
WPzP@l?0|c;Thjfwt8KL@=evs#<{BC`t*;L3WB}j;<BFGzy*k9q$xLl>c;BIh%iW~TM$K6Q+%@eZ7~zo2;pMQhh0+h;@Pt;0$xt%
_4pW~g|j#}TualBa@7v32cgEToe~gO-izvhIMu6IB~vyYt%2PdRs`gAxW;IgoyvygBUP!>3}hC+i$uEtplwc|*IeOieV4=)(G|HL
HbQKab=tkZCP0HZc#joZPh`qRmkr`9YZ-KFOd11FM?iiI=U8ErTQTnYb|1;ePlw0T36e4;A0f;UOU_<~X-o&$r(mlshuovCQVf4;
4kfGykZ^l@oZDl?3HW0MU}W4u@%Rb|^lehP?f6$UzcQZSIy36&0~5<-%KSu-u-Lei+2bS~?g;X-jF)fdBZw0GGmyME^&lhIaIdI=
hU~SVBuNup*!5fSY3#R9Mcqkc5;YY6D@l(6`5(DdUj#aa)`j?G@o@L~U&1??tbCh#Tj0umjLwHMY?xEFcF6cxpU<kq4nWf$!^;Df
7iJgZrWAOWI&wuew)-nX&#tX|b5Azb_@Mtg7<?JEi0O1>C~+j;CwTxca$i+|k;PXn+6l-SQHmL!<Fv(LF^V$mw2k1H_~nD9n-$Xt
0JW~+^d;A=Txro7J&+uM{!OxewPM|hpTbfzK|$|s{i8vA^gGf7X}s)m7f%>RQBW7KRdR-|9i8rFxr|TN8m!0lqp}IKVvyFz)7QX<
zJsB7nQ01p!Kj4;nIHn<D2)s}MSsAjW%2j08MiJ%S9SJ0{G`um`#E$~!#IR`Qg_LD#3_hv$OH;-U*dUSI%!*<w>s2dc~b7#HA52{
iN;HGSR~yZ8<(Q%!(Y(e4%zTC*9z<*O7=CSXRp8^V_xF<RROsV=zf}RO^+k`#ijGem26V>tH~G=z#l&>^x?5oVUP)hj>DLS{1j1Z
Sw7EH9|o_=jR~*&=UG6f!7lm?C|o4`Irk-)Ye%dw3-u8{f*8~$idS`7k3f$DEfUhM7I(hNOgxsI38Dr<<1;w|hvfB!siMSlqtG`?
=eERjf;Vz{N+S8gJQLezLSg6hwIZ8gl2eHjSGZED2L(1)w6m79OZa@6|K|_#BAty)bH*>JMJ9S&D+qFe<LlB#{?w5F%6vlSo`ZN+
9mxFz|F7tM+#5xSOV3mQSjC98Ab12=jBEC-Wppe}xWx<@ZB5SErt7?0@$wxVk1YZFPq&p9Ok=9I?B*Uh(VxtM9m8QtPd)%UI!`wk
fUKtiY$q7gSlArJxXF`Ac~1XVR?u_uNW<3O5tH#1aykz5arZJ;8O~*(bK8WZQrhA^Rl<n?->6=52da9(`A9xzKHIdHqj+n7f4e1V
SE$)mPCr))(A(b~fUn^ukJh<`lem!3X9@LGkL)qs1JuztWb&0JBZohvo|6Sn6ZZB*BqW3pcpxsvquZ0Qsp%TZGc1eR96ca5YAsS<
IqMn(6Hl`%(8f##c4g(EP?Cm$|5xOh9DYV*hS8+5YeV?s4br~)H4!aA7YdukaYaM9=pE!)Ikt$*5Pt-6X7!)}2euOAi?$XW#A{iB
ZEGMQ=~Gu$MA#-7a+X$*gurnY<n#zmM|#&qO`1O^AR_;clHS76nOTaDwZG<9j7FC8)VNyWLEE85h9auoxLNbnoenOgagG=Dz{2Az
dJxP`vRaQBA%9Pls@|3LFuc-r<!EHi#XZ|buhSXv(<S`Gk+u$wqRj_N@zKEG<C0|<!PibIkxxb9JOjVF(+el1f?}(uyA4kj#pd$H
kIc5Mh1XB1fjz$yM>b1^{z?}1k{R0dWG&Ne^&NQUx$W-N7hiZ|YWEI(koJQa)6T~l9);Tp{8xEl+*qkYoqye;r9XUe5V#{k{W*5I
|6+iW0=16%=<V1sJYAA1-XRiaFP=rZ_{uML6q-2Fpya74oGQ;3?8?X-9%Ks~7@1_h=XB{I>@_pa5X2hs+&CeSozh7kR~jNTZugVc
s_QDB4fw(SKs44R5`qOQH>}uKf5xl$3G`!iNKVwH)_#gA5=lp&G=3mYRU)Qdt`<BgETa>WJrY*637fgV(ls6B@qCBDw`1gE@amf|
n~1dT)=f2{gS><_$~rxee43l_O#O-D+AB_fxNI}Fqo*dqx{4qfE|cOZ4J|&Q{)yDJ`+ja;ob@%-54<PPDDh?CT+~_CPvEc54=t?v
^(5`j>YtVcFzJ5dcFf%T0qw)-NsXm()_MB9wC}=k@|6`dp>u-|L!_e@vaqH~$iM5qJ=f$;VYe}$3~uyZ?<IxH0hu;KNL4+Wsgra*
sv`yqcy~p@5NK9MUdNMF@Op+`tiBmof`+u4eff8Lx7HPrKX_30bph(o`@XC&m|o|p;j0#)EU1oIS&OglaMd1!`(>Va+SImG`MXRJ
g6(8UdfAr@;(UooIGtJ@6L=0+33A%Uy?YpB#3BwrIBxu7{FP%FE)Be7OJXdw%yfz5K9~#Un%{1fuTCH+-Xn(MlnrWrC|(kaLaB5a
m<&>g7H31=yxby}kVztElkKEvvI)5F|AeNpk=LoJjtG8hqniu(`s9c(E*vtS|D)1mPFsW|kfs^yotvh$Vs5A!i4y%~Ztg{7?KR?A
af3sa8_)u7JR(G9qjRs-uSg`nNlg;p*E!hqaes(}Gli<1nF4Nx6q&m?GB4hx(7OQWt1nK=mI8=Q+8Mo(A%bxpxCF2!ybG-Zf6(yH
xJbA=u%68Zp>hM6lpEU-3FS$;!1`YK2n9C@0t5$-M;XzfTDdn&a`@LLR|q7P?UTSeGx?h)AL)qz-PQh3Gm)K6fE1_xUs&;eNH4U4
1cdXM?^W|sidQYQMn9QyX2jgivb>Lgu~y%4bs5kCSoGddD}M{Yq%*uaYJJdqXvTMwrGbKu!J(f)$it92SmPJl!Ag?tCGbQ$jzd5$
i1WFuj(lS#0Kes@tjfn%4{hl`hIg1>u-Z4q17HMNu?fU%boBS{0=vh#p$>JF#2KmiN^#J~hH#ldyimw)r$zdmUX0YKrf~|kC4Ka9
(M&T*OK+Vb`~^p&3ko!uJRUD9v}SqaZT1Rw&suUDi5mE;r!!v)Is~uU6>1P%@3hyawMgpErXyMQLODGyE2fZ!(;s4rZ-{P$YCd8B
h-+%h7T*CHSRQj*ItG|_5&;57M6x_Ldjf_khIUmdXUSBI8lZ{XpiPttbG{|{d|j)BfzYrSbCrN$W?{}mnw4<jvVLlN@P<B}5qa#f
GwrYBd$T}5Jdil$i6_pT5iHjx-B%SH;EGizN^xbQn<jsvie>RqS36qrSM}wu*GtQK?vh3#B{_6~28WmV=VPu^Wo|sfUS<P)`XE=5
!z&xkQ6L~Es-{PcHl<`xwv0D)j-~yEYbxwCSo+RB(j2A`m;4GkvZmnBa}<=LQRLW-&h;V==i(|KT4z-jIE8jQ>&_XNT;9uX&e?Tj
Z&naf4wU(N*@tb>i3m-HUW3S|c%G0TC3kDE)xQl&1>0wtCTe3~eg|0LIO9T<StXJN!75%qPPH<nd~rSL>;S6@tp~G)_M&FjBTSXo
AcQ(;k;*q4ueY6)!r@+B6hfUHJg=gQs+sMW5asm`$xO@DW6}Z(HnRO+^s@S~=rPC@%)pIW4-{9l$3i6+;I;7E=GO~zks6hu%YS)&
;A;J}noM^z@SK~dZSmB)X|Q5I_$=wDo=7JbpNSdl!X<V<G>Mm>JlypS9xSVDvG(a81Oy8>3@u=zkQ50Ts2l40^-~u*6>Vbp(ao4@
qK*g<OyIYznnnGmoGn>2vB@a*Fv`?dU<B3eG50J5W5sDHtq9F@qzamG`prFBa)7YcjF{6tD1$kzPuvAms~b7QMQ){Q&BHd2q5uV$
CqE(qOmXR3WlKbO#BgXvBROLRqeZY?%yEchWYq%^j}_W6+qAVE>f}ztfOtA*1NDe_PN+m}8SjBRe8w>Pzg0rC@mo+|>Z`^Xz-qi-
z%4?ZO6IJM**5hg(1qK@ogfvu%i@~?P8FFIiF?o)`0OM|&Lk?H!YGa#l&B@vCg3%GrUWv9s{ziyRaUxD=Y)WxBpGSOzFA;Su5zpc
0@~CWlQ{$h@o!e}+Tqohcz|mMY8lMeT8q9VjbInp-^*vhTsm@5x?hh~P+CD1lF#<?LXlw<Ez~Pu{}X4*tUO>oeLK>bxUphqBZSr{
xE8{Hod?gs+Sh>-)f|dz86Qnl|6al)u2+vCE_U8E2rPmFh!_4>>kKjbhl_o=f8rZlfu-k|rZBOOd#3q#NCm#tYLA{rk40hbsGE;5
NC!~R66B1(nQnT$z`SQw)(nYm(X)Bi9bjdUx+IWyF+K$D3PN~Wp(;ow<E8UrT%=any*u<5#!%aR1Znw8d;@t1#W3uoA<fz;3q4^=
Y02tF2{5|!$_t<61ca>Pv!QN3+neOBgKbtlUPOe>5wez-T!znCa(L&eZrBYA+?qF$$5NfIIWTZH=pa5I@3;krwb6rEbZ}O2rcwB=
t3OyEZfUzO4UTuHAHfNE6As3nrfe!mR&OvQ>AfSoHRg%wxoE7>dJe7WRHmqvcx)n2z{X4TP&By&0<CAUJl`oJ{b$xu?DV1g0)1Fj
iOp2<JaNA7m5B3wc|wnD0S6is2wy8$v=zUU1WDhYI)M0y-Mt^-Q63hr>rl>=);Pbw#U~)DDwuT}8Xs_v@B4(AIp8=M03ggaY7Tbq
s^~-u{&;L<0%NZ4-`ikmJzi!@iwI~n(O3hs5Rb`hHz7^bc3S22XxZzN76sL|?yBgLtfp5e8=N1%LGH!|@BhRMJ+|+kqDllU@=w$P
d-;g!(H*;8XAkj7i+LpuccD2E9b9MPPmZ}PJjiPe%6b*@za_*tN`Mb`(5VBRj3}Y|R>b$S(@~$4?T;|BOZ!=^8B`3-VvfzW(WH0n
B(;D?6Jlf5z0r#Yk$#mt$HT+U)u$bvS_p@CeTVx-F??Ia5ZB|8P|)-mK;@MJR?BXvZe32;WKuFoP>Ir*)e(}&7r&4;fbPEHYZMVl
KoPTi5A2k6zFiG4%n5k#bo#s1zY=y@UAX5&+TYP^z@R-`2re{Cj&J75N6=ywN$&XkV%{ZZyB<f@nSb%w2a&)r{8BG4jXvUf;Eh2z
>LP!_qr6fi6xl%Sy~Y@A+_3Oq00000nk*^icb1eR00HqyfT;oi50<_`vBYQl0ssI200dcD
"""
files=lzma.decompress(base64.b85decode(b''.join(payload.split())))
if hashlib.sha256(files).hexdigest()!='c161439e9eeaed4841c940f03d77ebce545e86e187c0b5d79c3de1c7e595fb74':
    raise SystemExit('Damaged AngularRead bundle')
data=json.loads(files)
if mode=='--show':
    for k,s in data.items():
        if k.endswith('.lean'):print('-- '+k+'\n'+s)
    raise SystemExit
path=next(p for p in (root/'ReversalProofs.zip',root/'AxisReal.olean') if p.is_file())
if hashlib.sha256(path.read_bytes()).hexdigest()!='3a3149826c9701b25ee60fb57db313fa67d832be3078287918b06a68495b1267':
    raise SystemExit('Prior source archive changed')
with zipfile.ZipFile(path) as z:
    for f in z.namelist():
        data[Path(f).name]=z.read(f).decode()
if mode=='--unpack':
    for name,s in data.items():
        p=root/name
        if not re.fullmatch(r'[\w.-]+',name) or p.is_symlink() or (p.exists() and p.read_text()!=s):
            raise SystemExit('Conflict '+name)
    for name,s in data.items():
        if not (root/name).exists():
            with (root/name).open('xb') as f:f.write(s.encode())
    print('Restored',len(data),'files. Recheck with python3 -B run_angular.py')
else:
    exec(compile(data['run_angular.py'],'run_angular.py','exec'))











