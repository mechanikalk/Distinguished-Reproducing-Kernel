import fs from 'node:fs/promises';
import path from 'node:path';
import { Presentation, PresentationFile, FileBlob } from '@oai/artifact-tool';
import { finalizePresentation, applyPresentationChartFont } from '/Users/socrates/.codex/plugins/cache/openai-primary-runtime/presentations/26.1007.11041/skills/presentations/container_tools/artifact_tool_utils.mjs';

const ROOT='/Users/socrates/projects/physics/fpl/v2';
const BUILD=path.join(ROOT,'tmp/compact-dual-presentation');
const OUT=path.join(ROOT,'output/compact-dual-presentation');
const SKILL='/Users/socrates/.codex/plugins/cache/openai-primary-runtime/presentations/26.1007.11041/skills/presentations';
const PY='/Users/socrates/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/bin/python3';
const P=Presentation.create({slideSize:{width:1280,height:720}});
const C={bg:'#F9F8F4',ink:'#152A3B',muted:'#596773',plus:'#A34F26',minus:'#087D82',light:'#D6DCD9'};
const FONT='Helvetica Neue', MATH='STIX Two Text';
const source='/Users/socrates/projects/physics/fpl/papers/ch2-cp2-common-origin/tex/';
const refs={
  geometry:source+'compact-dual.tex\nJohn R. Parker, Notes on Complex Hyperbolic Geometry, Sections 2–3. https://www.maths.dur.ac.uk/users/j.r.parker/img/NCHG.pdf',
  kernel:source+'quantum-kernel.tex\nN. Aronszajn, Theory of reproducing kernels (1950). https://doi.org/10.1090/S0002-9947-1950-0051437-7',
  generators:source+'geometric-generators.tex',
  dirac:source+'dirac-and-paths.tex\nX. Dai, Lectures on Dirac Operators and Index Theory, Chapter 2. https://web.math.ucsb.edu/~dai/book.pdf',
  drk:ROOT+'/Drk/Papers/NoFreeParameters/GlobalReturnSuccessor.lean\n'+ROOT+'/Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean\n'+ROOT+'/Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean',
  lorentz:source+'lorentz.tex\nDreiner, Haber and Martin, Two-component spinor techniques (2010). https://doi.org/10.1016/j.physrep.2010.05.002',
  wick:ROOT+'/scripts/check_kernel_spinor_spacetime.py\nJoseph Samuel, Wick Rotation in the Tangent Space. https://arxiv.org/abs/1510.07365',
};
let counter=0; const notes=[];
function text(slide,str,x,y,w,h,size=30,color=C.ink,font=FONT,bold=false,align='left'){
 const s=slide.shapes.add({geometry:'textbox',name:`text-${++counter}`,position:{left:x,top:y,width:w,height:h},fill:'none',line:{fill:'none',width:0}});
 s.text=str; s.text.style={fontSize:size,typeface:font,color,bold,alignment:align,verticalAlignment:'middle',insets:0,autoFit:'none',wrap:'none'};return s;
}
function eq(s,str,y,size=40,color=C.ink,x=74,w=1132,h=66){return text(s,str,x,y,w,h,size,color,MATH,false,'left');}
function body(s,str,y,size=29,color=C.muted,x=74,w=1132,h=72){return text(s,str,x,y,w,h,size,color,FONT);}
function slide(title,explanation,sources,backup=false){
 const s=P.slides.add();s.background.fill=C.bg;
 text(s,title,74,46,1132,72,44,C.ink,FONT,true);
 text(s,String(P.slides.items.length).padStart(2,'0'),1170,671,40,22,17,C.muted);
 if(backup)text(s,'Technical detail',74,672,600,22,17,C.muted);
 s.speakerNotes.text=explanation+'\n\nSources\n'+sources;
 notes.push({slide:P.slides.items.length,title,notes:explanation,sources});return s;
}
function matrix(s,rows,x,y,cw=190,ch=69,size=37){
 const n=rows.length,w=rows[0].length*cw;
 text(s,'(',x-78,y-58,80,n*ch+64,n*ch*1.12,C.ink,'STIX Two Math',false,'center');
 text(s,')',x+w-2,y-58,80,n*ch+64,n*ch*1.12,C.ink,'STIX Two Math',false,'center');
 rows.forEach((row,i)=>{
  row.forEach((v,j)=>text(s,v,x+j*cw,y+i*ch,cw,ch,size,C.ink,MATH,false,'center'));
 });
}
function plot(s,series,yTitle,xTitle,limits={}){
 const ch=s.charts.add('scatter',{
  position:{left:70,top:267,width:1130,height:326},
  series:series.map((v,i)=>({...v,xValues:v.xValues.map(x=>Number(x.toPrecision(12))),values:v.values.map(x=>Math.abs(x)<1e-14?0:Number(x.toPrecision(12))),line:{fill:i?C.minus:C.plus,width:3.5,style:'solid'},marker:{symbol:'none'},fill:i?C.minus:C.plus})),
  scatterOptions:{style:'line'},hasLegend:true,legend:{position:'bottom',overlay:false,textStyle:{fontSize:21,fill:C.ink}},
  xAxis:{title:{text:xTitle,textStyle:{fontSize:21,fill:C.ink}},textStyle:{fontSize:18,fill:C.muted},line:{fill:C.light,width:1},majorGridlines:null,...limits.x},
  yAxis:{title:{text:yTitle,textStyle:{fontSize:21,fill:C.ink}},textStyle:{fontSize:18,fill:C.muted},majorGridlines:{fill:C.light,width:1},line:{fill:C.light,width:1},...limits.y},
  chartFill:C.bg,plotAreaFill:C.bg,chartLine:{fill:'none',width:0},plotAreaLine:{fill:'none',width:0}
 });applyPresentationChartFont(ch,{fontFamily:FONT});return ch;
}

// 1. The geometry is the starting datum. No physical base or product space is supplied.
{
 const s=P.slides.add();s.background.fill=C.ink;
 text(s,'CH² / CP²',74,132,1130,100,78,'#FFFFFF',MATH);
 text(s,'Geometry from the DRK kernel',74,266,1130,86,52,'#FFFFFF',FONT,true);
 text(s,'Metric, curvature, operators, and physical interpretation',77,391,1110,72,29,'#C7DADD');
 text(s,'A geometry-first development',77,579,1000,42,25,'#C7DADD');
 s.speakerNotes.text='Take the CH2/CP2 compact-dual geometry and the specified degree-three DRK kernels as the starting data. Follow a Kaluza–Klein style order of exposition: specify geometry, derive the metric, calculate its properties, construct operators and states, then discuss physical interpretations. The deck introduces no spacetime product ansatz. The main talk is slides 1–26, with technical details and references on slides 27–30. Allow approximately 40 minutes.\n\nSources\n'+refs.geometry+'\n'+refs.kernel;
 notes.push({slide:1,title:'CH² / CP²: Geometry from the DRK kernel',notes:s.speakerNotes.text});
}
{
 const s=slide('The compact-dual geometry','The two manifolds have real dimension four and share the isotropy group H = S(U(2) × U(1)). Cartan duality identifies their isotropy representations. In the complexified Lie algebra, the noncompact tangent subspace p is replaced by i p, and [iX,iY] = -[X,Y]. This changes curvature sign. It relates two realizations, rather than forming a product manifold. The effective connected holomorphic isometry groups are PU(3) and PU(2,1). The displayed SU groups retain the homogeneous carrier action.',refs.geometry);
 eq(s,'CP² = SU(3) / H',178,47,C.plus);
 eq(s,'CH² = SU(2,1) / H',261,47,C.minus);
 eq(s,'H = S(U(2) × U(1))',362,38);
 eq(s,'g₋ = h ⊕ p                 g₊ = h ⊕ i p',458,38);
 body(s,'A common tangent representation with opposite curvature signs',574,29);
}
{
 const s=slide('The carrier and the tangent plane','Use homogeneous coordinates Z=(Z1,Z2,Z3) and affine coordinates [z1:z2:1]. The compact carrier has a positive Hermitian form. The noncompact carrier has signature (2,1), and its negative lines form CH2. At a reference line L, the orthogonal complement E has complex dimension two. The projective tangent is Hom(L,V/L), so the L* factor matters under general isotropy transport. In particular diag(A,lambda) acts by lambda^{-1} A on the tangent, not simply by A. These ranks supply later representation constructions without first specifying a physical spacetime.',refs.geometry);
 eq(s,'V ≅ ℂ³                 L ⊂ V                 E = L⊥ ≅ ℂ²',177,40);
 eq(s,'T¹˒⁰ₗ X ≅ Hom(L, V/L) ≅ L* ⊗ E',281,40);
 eq(s,'Z = (z₁, z₂, 1)                r² = |z₁|² + |z₂|²',391,37);
 body(s,'CP²: all projective lines',500,29,C.plus);
 body(s,'CH²: negative lines, represented by r² < 1',557,29,C.minus);
}
{
 const s=slide('The kernel fixes a metric potential','Let epsilon=+1 on CP2 and epsilon=-1 on CH2, with B=1+epsilon |z|^2. The common local kernel formula is K_epsilon(z,w)=(1+epsilon z dot conjugate(w))^{3 epsilon}. The diagonal potential is Phi=log K(z,z)=3 epsilon log B. The compact kernel is globally a section of O(3) external tensor conjugate O(3); the scalar expression is chartwise. The line metric is ell=Kdiag^{-1}. The cubic degree matches the anticanonical degree on CP2. The stated kernel is part of the starting data.',refs.geometry+'\n'+refs.kernel);
 eq(s,'K₊(z,w) = (1 + z · w̄)³',169,44,C.plus);
 eq(s,'K₋(z,w) = (1 − z · w̄)⁻³',247,44,C.minus);
 eq(s,'B = 1 + εr²',350,38);
 eq(s,'ε = +1: CP²       ε = −1: CH²',350,30,C.muted,540,650);
 eq(s,'Φε = log Kε(z,z) = 3ε log B',438,45);
 body(s,'The metric comes from the Hessian of this potential',574,29);
}
{
 const s=slide('Differentiating the kernel diagonal','Differentiate Phi=3 epsilon log B, treating z and conjugate z as independent coordinates. First, partial_i Phi=3 conjugate(z_i)/B. Differentiating in conjugate(z_j) gives h_{i bar j}=3(delta_ij/B-epsilon conjugate(z_i) z_j/B^2). This is the Hermitian coefficient matrix derived from the kernel. For the manuscript metric with holomorphic sectional curvature epsilon, set G=(4/3) Re sum h_{i bar j} dz_i tensor dbar z_j. Distinguish h, which follows directly from log K, from the scaled real metric G used for distances and curvature in the slides.',refs.geometry+'\n'+refs.kernel);
 eq(s,'∂ᵢ Φε = 3 z̄ᵢ / B',178,46);
 eq(s,'hᵢⱼ̄ = ∂ᵢ ∂ⱼ̄ Φε',287,44);
 eq(s,'hᵢⱼ̄ = 3 δᵢⱼ / B − 3ε z̄ᵢ zⱼ / B²',375,44);
 eq(s,'ds² = (4/3) ∑ hᵢⱼ̄ dzᵢ d z̄ⱼ',488,39);
 body(s,'This normalization sets the holomorphic sectional curvature to ε',593,25);
}
{
 const s=slide('The 2 × 2 Hermitian metric','Substitute i,j=1,2 into the Hessian. Since B=1+epsilon(|z1|^2+|z2|^2), the first diagonal numerator is B-epsilon |z1|^2=1+epsilon |z2|^2. The second is analogous. The off-diagonal entries are conjugate, as required. At the origin h=3 I2 and the real metric G=4 I4 in the affine coordinates. Both branches are positive on their domains. The factor epsilon labels curvature sign, not metric signature.',refs.geometry+'\n'+refs.kernel);
 eq(s,'hε = (3/B²)',285,39,C.ink,74,240);
 matrix(s,[['1 + ε|z₂|²','−ε z̄₁ z₂'],['−ε z̄₂ z₁','1 + ε|z₁|²']],395,230,320,90,40);
 eq(s,'B = 1 + εr²                 hε(0) = 3 I₂',482,37);
 body(s,'One formula describes both positive metrics',586,30);
}
{
 const s=slide('The 4 × 4 real metric','Write h11=a, h22=b, h12=u+i v and h21=u-i v. Use the real coordinate order (x1,y1,x2,y2), where zj=xj+i yj. Expanding sum h_{i bar j} dzi dbar zj gives the displayed matrix. In particular the imaginary part contributes +2v(dx1 dy2-dy1 dx2). Multiplication by 4/3 implements the chosen curvature normalization. The four coordinates label points of the geometry. Once the kernel and normalization are fixed, the entries are specified functions, not ten independently variable spacetime metric fields.',refs.geometry+'\nOwn expansion of the Hermitian line element');
 eq(s,'zⱼ = xⱼ + i yⱼ           h₁₁ = a,  h₂₂ = b,  h₁₂ = u + iv',159,32);
 eq(s,'Gε = 4/3',331,40, C.ink,74,235);
 matrix(s,[['a','0','u','v'],['0','a','−v','u'],['u','−v','b','0'],['v','u','0','b']],395,260,155,64,37);
 body(s,'Coordinate order: (x₁, y₁, x₂, y₂)',553,28);
 body(s,'The kernel fixes a, b, u, and v as coordinate functions',607,25);
}
{
 const s=slide('Radial and transverse distances','Rotate z to (r,0) with the common U(2) isotropy action. In these coordinates the real metric has eigenvalues 4/B^2 on the complex radial line and 4/B on its complex orthogonal complement. Each eigenvalue occurs twice in the real metric. The Hermitian determinant is 9/B^3. Therefore det_R G=256/B^6 and the volume density is 16/B^3. At r=0 the radial splitting becomes nonunique, but the metric is isotropic and nonsingular. In CH2 the boundary lies at infinite metric distance.',refs.geometry+'\nDirect determinant and radial specialization');
 eq(s,'z = (r,0)              B = 1 + εr²',163,38);
 eq(s,'ds² = 4 |dz₁|² / B² + 4 |dz₂|² / B',259,43);
 eq(s,'det hε = 9 / B³',367,40);
 eq(s,'dvol(Gε) = 16 B⁻³ d⁴z',454,43);
 body(s,'The same potential determines lengths and volume',579,30);
}
{
 const s=slide('Connection and geodesics','For the Kahler metric, the only nonzero complex Christoffel symbols of pure type are Gamma^k_ij= -epsilon(delta_i^k conjugate(z_j)+delta_j^k conjugate(z_i))/B, and their conjugates. Constant metric scaling does not change this connection. The geodesic equation becomes zddot^k -(2 epsilon/B)(conjugate(z) dot zdot) zdot^k=0. Along a real radial geodesic the line element is ds=2 dr/B. Integrating from the origin gives d+=2 arctan r and d-=2 artanh r. CP2 affine r extends to infinity with distance pi, while CH2 has r<1 and unbounded distance.',refs.geometry+'\nDirect differentiation of the metric');
 eq(s,'Γᵏᵢⱼ = −(ε/B)(δᵏᵢ z̄ⱼ + δᵏⱼ z̄ᵢ)',177,40);
 eq(s,'z̈ᵏ − (2ε/B)(z̄ · ż) żᵏ = 0',283,43);
 eq(s,'d₊(0,r) = 2 arctan r',407,39,C.plus);
 eq(s,'d₋(0,r) = 2 artanh r',487,39,C.minus);
 body(s,'Compact distance closes at π. Hyperbolic distance grows without bound.',590,26);
}
{
 const s=slide('Curvature changes sign','For a G-orthonormal real two-plane spanned by X,Y, define cos theta=G(JX,Y). In a complex space form with holomorphic sectional curvature epsilon, its sectional curvature is epsilon(1+3 cos^2 theta)/4. Thus holomorphic planes have curvature epsilon and totally real planes have curvature epsilon/4. The real sectional curvature is not a single constant. The chart plots exact analytic functions sampled for display. This plane dependence and its simultaneous sign reversal make the compact dual concrete.',refs.geometry);
 eq(s,'Ksec(θ) = (ε/4)(1 + 3 cos²θ)',159,42);
 const theta=Array.from({length:61},(_,i)=>i*Math.PI/120);
 plot(s,[{name:'CP²',xValues:theta.map(t=>t*180/Math.PI),values:theta.map(t=>(1+3*Math.cos(t)**2)/4)},
 {name:'CH²',xValues:theta.map(t=>t*180/Math.PI),values:theta.map(t=>-(1+3*Math.cos(t)**2)/4)}],'Sectional curvature','Kähler angle θ (degrees)',{x:{min:0,max:90,majorUnit:30},y:{min:-1,max:1,majorUnit:0.5}});
 body(s,'Holomorphic planes: θ = 0°                 Totally real planes: θ = 90°',615,24);
}
{
 const s=slide('Both metrics are Einstein','The Ricci tensor in complex coordinates comes from -partial_i partial_barj log det h. Since det h=9 B^{-3}, this yields Ric_{i barj}=3 partial_i partial_barj log B=epsilon h_{i barj}. Translating to the real metric G=(4/3) Re h gives Ric(G)=(3 epsilon/2)G and real scalar curvature R=6 epsilon. Consequently the Riemannian Einstein tensor plus Lambda G vanishes with Lambda=3 epsilon/2. This is a calculated Einstein geometry for the given metric. It is not yet a dynamical equation for a separate physical spacetime metric. If G is scaled by L^2, Lambda becomes 3 epsilon/(2 L^2).',refs.geometry+'\nRicci calculation from the displayed determinant');
 eq(s,'Ricᵢⱼ̄ = −∂ᵢ ∂ⱼ̄ log det hε = ε hᵢⱼ̄',162,40);
 eq(s,'Ric(Gε) = (3ε/2) Gε',281,47);
 eq(s,'R = 6ε',372,44);
 eq(s,'Ric − ½ R G + ΛG = 0       Λ = 3ε/2',477,40);
 body(s,'The kernel-derived geometry satisfies an Einstein identity',589,28);
}
{
 const s=slide('Symmetries become differential operators','Let A be a homogeneous 3x3 generator in su(3) or su(2,1). Differentiating [Z] -> [exp(tA)Z] at Z=(z1,z2,1) gives the displayed v_A. Its real vector field is X_A=v_A^i partial_zi+conjugate(v_A^i) partial_barzi. The finite action preserves G, so its Lie derivative vanishes. There are eight real Killing generators on either geometry. To act on sections, include the induced line factor. For compact homogeneous cubics P, U_gP=P(g^{-1}Z) and dU_A=-v_A^i partial_i-3 a_A, with a_A=A33+sum A3j zj. The line term is essential for general projective transformations.',refs.generators);
 eq(s,'A ∈ su(3)  or  su(2,1)',161,40);
 eq(s,'vᴬᵢ = Aᵢ₃ + ∑ Aᵢⱼ zⱼ − zᵢ(A₃₃ + ∑ A₃ⱼ zⱼ)',264,33);
 eq(s,'Xᴬ = ∑ (vᴬᵢ ∂ᵢ + v̄ᴬᵢ ∂ᵢ̄)',361,38);
 eq(s,'ℒₓ G = 0',461,46);
 body(s,'Eight isometry generators act on points and lift to kernel states',582,29);
}
{
 const s=slide('Metric volume and reproducing measure','The real metric volume is 16 B^{-3} d^4z, but the coefficient measure also contains the line metric ell=Kdiag^{-1}. The exact noncompact pairing is dmu_-=2/pi^2 d^4z on the ball. The compact coefficient pairing is dmu_+=20/pi^2 B^{-6} d^4z on the affine chart. Equivalently the compact section norm is 10 times its fiber norm integrated against Fubini-Study probability volume. These measures make the scaled monomials orthonormal and give exact reproduction. The identity is a projector composition law. The kernel, fiber metric, and measure must be used together.',refs.kernel);
 eq(s,'ℓε = Kε(z,z)⁻¹',154,37);
 eq(s,'dμ₊ = (20/π²)(1 + r²)⁻⁶ d⁴z',246,38,C.plus);
 eq(s,'dμ₋ = (2/π²) d⁴z',327,38,C.minus);
 eq(s,'∫ Kε(z,x) Kε(x,w) dμε(x) = Kε(z,w)',451,39);
 body(s,'The line metric and volume combine into the exact kernel pairing',581,28);
}
{
 const s=slide('The compact kernel has ten modes','The compact multinomial expansion is K+(z,w)=sum_{|alpha|<=3} 3!/[alpha!(3-|alpha|)!] z^alpha conjugate(w)^alpha. It spans all polynomials of total degree at most three in the affine chart, or homogeneous cubics in three homogeneous coordinates. Thus H+=H0(CP2,O(3)) is Sym^3 V* and has dimension binomial(5,3)=10. The star denotes the dual under the section-action convention. On the ball K- has coefficients (|alpha|+2)!/(2 alpha!), with no degree cutoff. These yield an infinite-dimensional Bergman space. The compact and noncompact spaces have corresponding constructions but are not the same Hilbert space.',refs.kernel);
 eq(s,'ℋ₊ = H⁰(CP², O(3)) ≅ Sym³ V*',161,41,C.plus);
 eq(s,'dim ℋ₊ = 1 + 2 + 3 + 4 = 10',265,46,C.plus);
 eq(s,'ℋ₋ = span{K₋(·,w)} completed',381,40,C.minus);
 eq(s,'Degrees 0, 1, 2, 3, …             dim ℋ₋ = ∞',471,36,C.minus);
 body(s,'Finite compact states and an infinite noncompact realization',587,29);
}
{
 const s=slide('Distance becomes quantum overlap','Normalize kernel sections by |z>=K(.,z)/sqrt(K(z,z)). Then P(z,w)=|K(z,w)|^2/[K(z,z)K(w,w)] is the squared coherent-state overlap, interpreted as transition probability with the Born rule. At w=0, P+=(1+r^2)^-3 and P-=(1-r^2)^3. Substitute r=tan(d+/2) or tanh(d-/2) to get cos^6(d+/2) and sech^6(d-/2). Homogeneity extends the relation to arbitrary points. Distances use the real metric G with holomorphic sectional curvature +/-1. The plot compares the laws over 0<=d<=pi, the full compact range. The CH2 curve continues to arbitrarily large d. The distance d is on the geometric coherent-state label manifold, not the unrestricted ambient CP9 distance.',refs.geometry+'\n'+refs.kernel);
 eq(s,'P₊ = cos⁶(d₊/2)              P₋ = sech⁶(d₋/2)',155,40);
 const ds=Array.from({length:81},(_,i)=>i*Math.PI/80);
 plot(s,[{name:'CP²',xValues:ds,values:ds.map(d=>Math.cos(d/2)**6)},{name:'CH²',xValues:ds,values:ds.map(d=>1/Math.cosh(d/2)**6)}],'Squared overlap P','Geometric distance d',{x:{min:0,max:Math.PI,majorUnit:1},y:{min:0,max:1,majorUnit:0.25}});
 body(s,'The metric distance and transition amplitude describe the same kernel',615,25);
}
{
 const s=slide('The kernel fixes phase transport','The line metric ell=Kdiag^{-1} gives the Chern connection A=partial log ell=-partial log K=-3 sum conjugate(z_i) dzi/B. Its curvature is F=dbar A=partial dbar log K. With G=4 Re partial dbar phi and Phi=3 phi, the Kahler form is omega_G=(2i/3) sum h_{i barj} dzi wedge dbar zj, hence iF=(3/2) omega_G. This expresses the curvature of phase transport in terms of the metric geometry. A gauge-invariant cyclic phase is arg[K(z1,z2)K(z2,z3)K(z3,z1)] whenever the factors are nonzero. Its orientation and Berry-connection sign depend on the coherent-section convention. The line connection is an explicit geometric connection, not by itself a complete nonabelian gauge dynamics.',refs.kernel);
 eq(s,'𝒜ε = −∂ log Kε(z,z) = −3 ∑ z̄ᵢ dzᵢ / B',160,38);
 eq(s,'𝓕ε = ∂∂̄ log Kε(z,z)',277,45);
 eq(s,'i𝓕ε = (3/2) ωG',383,44);
 eq(s,'Θ₁₂₃ = arg[K₁₂ K₂₃ K₃₁]',489,41);
 body(s,'Metric curvature and interference phase share the same potential',589,27);
}
{
 const s=slide('The geometry supplies a Laplacian','Use the differential-sign convention Delta=div grad, which has nonpositive spectrum on compact functions. For the displayed real metric G, Delta_G = B sum_{i,j}(delta_ij+epsilon z_i conjugate(z_j)) partial_zi partial_barzj. There are no first-derivative terms in Kahler complex coordinates. At z=0 the operator is sum partial_z partial_barz, consistent with G(0)=4 I4. The nonnegative operator is -Delta_G. Its eigenfunctions give geometric modes, while exp(t Delta_G) is a heat semigroup on the appropriate domain. Isometries commute with Delta_G. These are geometric operators available for physical models, with their domains and time interpretation specified by the application.',refs.geometry+'\nInverse-metric calculation from hε');
 eq(s,'ΔG = B ∑ (δᵢⱼ + εzᵢ z̄ⱼ) ∂ᵢ ∂ⱼ̄',181,42);
 eq(s,'−ΔG fₙ = λₙ fₙ',302,46);
 eq(s,'[𝒰g, ΔG] = 0',418,43);
 body(s,'Eigenmodes, diffusion, and symmetry reduction now have explicit operators',560,29);
}
{
 const s=slide('Spinors and the compact Dirac operator','The canonical complex Spin-c bundle is S=Lambda^{0,*}T*CP2, with complex fiber ranks 1+2+1 in degrees zero, one and two. Its determinant line is Kcan^{-1}=O(3). Twist by O(3), the line carried by the compact kernel, and take D3=sqrt(2)(dbar_O3+dbar_O3^*). Then D3^2=2 Delta_dbar,O3. Higher Dolbeault cohomology of O(3) vanishes, so ker D3=H0(CP2,O(3))=H+, dimension ten. This identifies the reproducing projector with the degree-zero component of the Dirac zero-mode projector. The ten zero modes are scalar (0,0)-form components of this spin-c bundle, while retaining their nontrivial orbital SU3 representation. The twisted spin-c determinant is O(9), distinct from the twisting line O(3).',refs.dirac);
 eq(s,'𝒮₃ = Λ⁰˒*T*CP² ⊗ O(3)',158,40);
 eq(s,'D₃ = √2 (∂̄₃ + ∂̄₃*)',261,45);
 body(s,'∂̄₃ is the Dolbeault operator on O(3)',322,26);
 eq(s,'D₃² = 2(∂̄₃∂̄₃* + ∂̄₃*∂̄₃)',391,40);
 eq(s,'ker D₃ ≅ ℋ₊                  dim ker D₃ = 10',472,42);
 body(s,'The compact kernel is the degree-zero Dirac projection kernel',588,27);
}
{
 const s=slide('The carried frame generates the DRK return','Now apply the already developed geometry to the implemented DRK quarter-return construction. The state carries a unit vector nu and a unit determinant phase delta. The companion mu=delta(-conjugate(nu2),conjugate(nu1)) is derived from these fields. It is orthogonal to nu and has unit norm. Their frame W=(nu,mu) is unitary with determinant delta. The actual tangent generator reduces to Q=nu mu-dagger - mu nu-dagger because the trace term vanishes for this orthonormal pair. It obeys Q-dagger=-Q, Q^2=-I and det Q=1. Thus Q nu=-mu and Q mu=nu. This is the concrete update being connected to the geometric operators, not a claim of universal selection.',refs.drk);
 eq(s,'‖ν‖ = 1,   |δ| = 1          μ = δ(−ν̄₂, ν̄₁)',166,38);
 eq(s,'Q = νμ† − μν†',279,52);
 eq(s,'Q† = −Q           Q² = −I           det Q = 1',402,39);
 eq(s,'Qν = −μ                       Qμ = ν',503,41);
}
{
 const s=slide('One update acts on the whole state','The implemented state contains its kernel, determinant phase, direction, and indexed content in the algebraic span of kernel sections. In each valid state its own Q acts on every component. The return sends the direction to Q nu, retains delta, and pulls every section back by Q-dagger=Q^{-1}. Exact kernel invariance K(Qz,Qw)=K(z,w) makes the returned kernel equal to the original. The companion reconstructed from the new direction equals Q mu, so the generator reconstructed from the successor is again Q. Four steps return the displayed fields to their original values because Q^4=I and the section action has the same fourth power. In the noncompact case the Lean state module uses an algebraic section span; identifying its analytic completion uses the ball RKHS construction separately.',refs.drk+'\n'+refs.kernel);
 eq(s,'Σ = (K, δ, ν, {fₐ})',160,43);
 eq(s,'Σ′ = (K, δ, Qν, {fₐ ∘ Q†})',266,46);
 eq(s,'K(Qz,Qw) = K(z,w)',378,40);
 eq(s,'Q(Σ′) = Q(Σ)                    F⁴Σ = Σ',483,40);
 body(s,'The same carried action transports the geometry and all section content',593,26);
}
{
 const s=slide('The return becomes an operator on states','Embed the finite quarter in the geometric one-parameter subgroup U_t=exp(tQ)=cos(t)I+sin(t)Q. The implemented event is at t=pi/2. This is a natural interpolation supplied by the generator, not a determination of physical elapsed time. Its unitary section action is calU_t f(z)=f(exp(-tQ)z). The infinitesimal action is L_Q=-sum(Qz)_i partial_i. With calU_t=exp(-it H_Q), the dimensionless self-adjoint generator is H_Q=-i sum(Qz)_i partial_i. On the compact finite-dimensional space this has no domain issue; on the ball use the unitary representation and its generator domain. The action preserves the Chern geometry and commutes with the associated Laplace and Dirac operators under their natural lifts. Commutation is compatibility, not equality with those operators.',refs.drk+'\n'+refs.generators);
 eq(s,'Uₜ = exp(tQ) = cos t I + sin t Q',155,40);
 eq(s,'𝒰ₜ f(z) = f(exp(−tQ)z)',260,46);
 eq(s,'ĤQ = −i ∑ (Qz)ᵢ ∂ᵢ',373,43);
 eq(s,'𝒰ₜ = exp(−itĤQ)           Actual event: t = π/2',482,36);
 body(s,'A geometric motion becomes a unitary operator on the kernel states',592,27);
}
{
 const s=slide('A quarter return in coordinates','Choose nu=(1,0), delta=1, and mu=(0,1). Then Q=[[0,1],[-1,0]]. Its point action sends (z1,z2) to (z2,-z1), and its inverse section action sends f(z1,z2) to f(-z2,z1). For example, calU_Q z1=-z2 and calU_Q z2=z1. The homogeneous cubic realization decomposes under this SU2 subgroup into affine degrees zero, one, two and three, dimensions 1,2,3,4. Diagonalizing Q as diag(i,-i) gives weights a-b on z1^a z2^b, with a+b<=3, for H_Q. Their multiplicities are 1,1,2,2,2,1,1 at weights -3,-2,-1,0,1,2,3. All quarter eigenvalues are fourth roots of unity. The tangent quadratic Q^2=-I is not imposed on the entire ten-dimensional section representation.',refs.drk+'\nDirect polynomial representation calculation');
 eq(s,'ν = (1,0)              μ = (0,1)',154,39);
 eq(s,'Q =',270,47,C.ink,74,190);
 matrix(s,[['0','1'],['−1','0']],330,241,155,66,40);
 eq(s,'𝒰Q z₁ = −z₂             𝒰Q z₂ = z₁',430,43);
 eq(s,'ℋ₊ restricted to SU(2):     1 ⊕ 2 ⊕ 3 ⊕ 4',538,34);
}
{
 const s=slide('Lorentzian vectors from the rank-two frame','Use the rank-two complex frame as S. Its Hermitian square Herm(S tensor conjugate S) is real four-dimensional. Write X=x0 I+sum xa sigma_a. Its determinant is x0^2-x1^2-x2^2-x3^2. Congruence X -> A X A-dagger for det A=1 preserves this quadratic form, producing SL(2,C) as the double cover of SO+(1,3). SU2 is the rotation subgroup fixing I, and a positive rank-one product psi psi-dagger is a future null vector. This constructs Lorentzian vector algebra from the already supplied rank-two space. The object here is a derived quadratic vector space. Assigning it as a tangent bundle over an event space is a subsequent physical construction.',refs.lorentz);
 eq(s,'S ≅ ℂ²              X ∈ Herm(S ⊗ S̄)',157,39);
 eq(s,'X = x⁰I + x¹σ₁ + x²σ₂ + x³σ₃',263,43);
 eq(s,'det X = (x⁰)² − (x¹)² − (x²)² − (x³)²',376,43);
 eq(s,'X ↦ AXA†              A ∈ SL(2,ℂ)',486,39);
 body(s,'The determinant supplies a Lorentzian quadratic form and its spin action',591,26);
}
{
 const s=slide('A Wick-like metric from a carried direction','Given the positive real metric G and a G-unit real tangent direction n, define gamma=G-2 n-flat tensor n-flat. In a G-orthonormal frame beginning with n this is diag(-1,1,1,1), with Lorentz orthonormal-frame group O(1,3) and oriented subgroup SO(1,3). Equivalently rotate the first real coframe direction by i in the complexified real tangent space. This differs from multiplication by the original Kahler complex structure, which preserves G. The carried direction nu or the actual response direction mu can supply a local candidate after metric normalization. For a G-isometry Q and jointly transported n, the state-indexed metric obeys Q* gamma_Sigma-prime=gamma_Sigma. Both time-direction candidates pass this covariance test. The construction is local or on the pullback tangent bundle over carried states; it does not assert a global Lorentzian metric on all compact CP2. Technical details on the new connection appear later.',refs.wick);
 eq(s,'G(n,n) = 1              n♭ = G(n, ·)',154,39);
 eq(s,'γε,Σ = Gε − 2 n♭ ⊗ n♭',264,48);
 eq(s,'γε,Σ = diag(−1, 1, 1, 1)   in an adapted frame',383,35);
 eq(s,'nΣ′ = QnΣ          Q* γε,Σ′ = γε,Σ',492,37);
 body(s,'A local Lorentzian construction using the derived metric and carried state',595,25);
}
{
 const s=slide('Physical structures obtained from the geometry','Review the computations in their actual order. The compact-dual geometry and specified kernel give a metric, connection, curvature and volume. Positive kernel sections give a Hilbert space and exact reproducing pairing, and their overlaps are functions of geometric distance. Symmetries lift to unitary actions, while the actual DRK quarter acts on all carried content through the same Q. The complex geometry gives spin-c structures and the compact Dirac projector. Finally the rank-two Hermitian square and a local Wick-like metric give precise Lorentzian constructions. This is a progression of calculations from one starting geometry. Selection of the starting geometry is not part of the presentation.',refs.geometry+'\n'+refs.kernel+'\n'+refs.dirac+'\n'+refs.drk+'\n'+refs.lorentz);
 const rows=[['Metric and curvature','Lengths, geodesics, Einstein geometry'],['Kernel and pairing','States, amplitudes, exact composition'],['Connection and symmetry','Phase transport, conserved geometric structure'],['Carried DRK return','A common unitary action on retained states'],['Rank-two frame','Spinors and Lorentzian vector constructions']];
 rows.forEach((r,i)=>{text(s,r[0],74,163+i*87,375,57,28,C.ink,FONT,true);text(s,r[1],478,163+i*87,728,57,28,C.muted);});
}
{
 const s=slide('Calculations that now become available','This final main-talk slide proposes concrete applications, rather than a new starting axiom. First calculate coherent-state matrix elements of the actual quarter and interpolating subgroup, G_t(z,w)=<z|calU_t|w>, with composition supplied by the resolution of identity. Next compute spectra and representation decompositions of the derived operators and their response under the actual update. For the local Lorentzian construction, promote the carried direction to a smooth field on the region under study and calculate its induced connection and curvature. These are calculations to perform with the geometry already in hand. Any physical action, physical time calibration, or event-space identification is introduced at the point where the corresponding application needs it.',refs.kernel+'\n'+refs.drk+'\n'+refs.wick);
 eq(s,'Gₜ(z,w) = ⟨z|𝒰ₜ|w⟩',164,45);
 body(s,'Transition amplitudes for the actual return and its geometric flow',239,29);
 eq(s,'ĤQ,   −ΔG,   D₃',345,45);
 body(s,'Spectra, mode couplings, and symmetry sectors',420,29);
 eq(s,'γΣ,   ∇γ,   R(γ)',518,43);
 body(s,'Lorentzian curvature associated with a smooth carried direction',589,28);
}
{
 const s=slide('Normalization and scale','There are three separate symbols: Phi=log K, h=partial partial-bar Phi, and the real geometric metric G=(4/3) Re h. The last choice fixes holomorphic sectional curvature epsilon. In real components, G(0)=4 I4. Then Ric=(3 epsilon/2)G, R=6 epsilon and dvol=16 B^-3 d^4z. If a length scale L is introduced through G_L=L^2 G, the connection is unchanged while holomorphic sectional curvature, the Einstein coefficient and scalar curvature acquire L^-2. Volume acquires L^4. Coordinates z and the displayed kernel are dimensionless. This geometric normalization does not itself assign meters or seconds, or supply Planck’s constant.',refs.geometry,true);
 eq(s,'Φ = log K       h = ∂∂̄Φ       G = (4/3) Re h',164,36);
 eq(s,'GL = L²G',283,47);
 eq(s,'Ric(GL) = [3ε/(2L²)] GL        R(GL) = 6ε/L²',400,35);
 eq(s,'dvol(GL) = L⁴ dvol(G)',523,42);
}
{
 const s=slide('The actual return and Dirac heat flow','The compact Dirac heat flow converges in operator norm to the kernel projector because D3^2 is a nonnegative elliptic operator on a compact manifold with a spectral gap above zero. On ker D3=H+, the heat flow is identity for every nonnegative heat time. However the actual quarter sends the holomorphic section z1 to -z2. Therefore the DRK update cannot be identified with this heat flow. The natural lift is compatible with D3, in the sense of commutation, and transports its zero-mode space. Its own Hamiltonian generator is H_Q. The correct bridge is an intertwining/equivariance statement, not equality of the return with the heat operator.',refs.dirac+'\n'+refs.drk,true);
 eq(s,'exp(−τD₃²) → P₊        as τ → ∞',164,42);
 eq(s,'exp(−τD₃²) f = f        for f ∈ ℋ₊',278,40);
 eq(s,'𝒰Q z₁ = −z₂',392,46);
 eq(s,'[𝒰Q, D₃] = 0',505,43);
 body(s,'The isometry lift preserves the Dirac structure and has its own generator',596,25);
}
{
 const s=slide('The Wick metric’s connection','Let nabla be the Levi-Civita connection of G, alpha=n-flat and gamma=G-2 alpha tensor alpha. Since nabla G=0, nabla gamma=-2[(nabla alpha) tensor alpha+alpha tensor (nabla alpha)]. The difference C=Gamma(gamma)-Gamma(G) is C^a_bc=(1/2)gamma^{ad}(nabla_b gamma_cd+nabla_c gamma_bd-nabla_d gamma_bc). Thus the new connection is calculable from the metric already obtained and derivatives of the chosen unit direction. Its curvature is R(gamma)^a_bcd=R(G)^a_bcd+2 nabla_[c C^a_{d]b}+2 C^a_[c|e| C^e_{d]b}. This shows what a Lorentzian extension actually adds to the geometry. Global CP2 has Euler characteristic three, so this local construction cannot yield a smooth nondegenerate Lorentzian metric on all of CP2. On an open region, or a different event-space realization, calculate the field n and its transport explicitly.',refs.wick+'\nStandard difference-of-connections identity',true);
 eq(s,'γ = G − 2α ⊗ α                  α = n♭',154,40);
 eq(s,'∇γ = −2[(∇α) ⊗ α + α ⊗ (∇α)]',266,39);
 eq(s,'Cᵏᵢⱼ = ½ ∑ₗ γᵏˡ(∇ᵢγⱼₗ + ∇ⱼγᵢₗ − ∇ₗγᵢⱼ)',384,35);
 body(s,'Derivatives of the carried direction determine the connection change',501,29);
 body(s,'The resulting curvature can be calculated once n varies over the region',577,26);
}
{
 const s=slide('Sources','Primary project sources are the common-origin working manuscript, the implemented GlobalReturnSuccessor and IntrinsicPhaseSuccessor Lean modules, and the exact component audit check_kernel_spinor_spacetime.py. The slides derive the metric, real matrix, connection, curvature normalization and overlap-distance laws explicitly from their common starting data. Published and lecture references below provide the standard mathematical constructions. No claim of a complete physical field theory or of geometric selection is used in the exposition. Full source locators accompany the relevant slides in their notes.\n\nProject manuscript: '+source+'main.tex\nProject return: '+refs.drk+'\nAudit: '+ROOT+'/scripts/check_kernel_spinor_spacetime.py',refs.geometry+'\n'+refs.kernel+'\n'+refs.dirac+'\n'+refs.lorentz+'\n'+refs.wick,true);
 const rs=[['Compact dual and kernel','Kreder, CH²/CP² common-origin working manuscript'],['Hyperbolic geometry','Parker, Notes on Complex Hyperbolic Geometry (2003)'],['Reproducing kernels','Aronszajn, Theory of Reproducing Kernels (1950)'],['Spinors and Dirac operators','Dai, Lectures on Dirac Operators and Index Theory (2015)'],['Lorentz spinors','Dreiner, Haber, Martin, Physics Reports 494 (2010)'],['Tangent-space Wick rotation','Samuel, Classical and Quantum Gravity 33 (2016)']];
 rs.forEach((r,i)=>{text(s,r[0],74,157+i*75,390,51,25,C.ink,FONT,true);text(s,r[1],478,157+i*75,728,51,24,C.muted);});
}

await fs.mkdir(path.join(BUILD,'renders'),{recursive:true});
await fs.writeFile(path.join(BUILD,'speaker-notes.json'),JSON.stringify(notes,null,2));
const candidate=path.join(BUILD,'candidate.pptx');
await (await PresentationFile.exportPptx(P)).save(candidate);
console.log(`Authored ${P.slides.items.length} slides`);
const final=path.join(OUT,'compact-dual-geometry-slides.pptx');
const result=await finalizePresentation({workspaceDir:ROOT,candidatePath:candidate,finalPath:final,pythonExecutable:PY,
 integrityValidatorPath:path.join(SKILL,'container_tools/inspect_presentation_package_integrity.py'),
 layoutValidatorPath:path.join(SKILL,'container_tools/inspect_presentation_layout_geometry.py'),
 layoutArgs:['--expected-slide-size-emu','12192000,6858000','--validate-bullet-geometry','--validate-heading-fit'],
 requiredNativeChartOwnerSlides:[10,15],materializeLiteralChartWorkbooks:true,
 fontPolicy:{basis:'design',families:[FONT,MATH,'STIX Two Math']},verifyArtifactToolImport:true,
 receiptPath:path.join(BUILD,'validation-slides.json')});
console.log(JSON.stringify(result));
// Render the finalized file, so inspection corresponds to the actual deliverable.
const finalDeck=await PresentationFile.importPptx(await FileBlob.load(final));
for(let i=0;i<finalDeck.slides.items.length;i++){
 const blob=await finalDeck.export({slide:finalDeck.slides.items[i],format:'png',scale:1});
 await fs.writeFile(path.join(BUILD,'renders',`slide-${String(i+1).padStart(2,'0')}.png`),new Uint8Array(await blob.arrayBuffer()));
 console.log(`Rendered ${i+1}`);
}
console.log('Final PPTX rendered and ready for PDF export');
