import ReturnHomogeneousRight

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


theorem hg_scale_twice (p : Spine Q e f o)
    (bB : hg_scale Q e f b A B) (aC : hg_scale Q e f a B C)
    (ab : Times Q e f a b c) : hg_scale Q e f c A C :=
  ⟨p.associate ab bB.1 aC.1,p.associate ab bB.2.1 aC.2.1,p.associate ab bB.2.2 aC.2.2⟩

theorem hg_scale_reverse (p : Spine Q e f o)
    (sc : hg_scale Q e f a A B) (na : ¬ Origin Q a) :
    ∃ b, ¬ Origin Q b ∧ hg_scale Q e f b B A := by
  obtain ⟨b,rb,nb,_,ba,_⟩ := p.two_sided_inverse (product_axes sc.1).1 na
  obtain ⟨C,bc,_⟩ := hg_scale_exists p rb (hg_scaled_valid sc).2
  have ha := (hg_scaled_valid sc).1
  have first : hg_scale Q e f e A A := ⟨p.unit_left ha.1,p.unit_left ha.2.1,p.unit_left ha.2.2⟩
  have eq := hg_scale_unique p (hg_scale_twice p sc bc ba) first
  exact ⟨b,nb,eq ▸ bc⟩

theorem hg_scale_add (p : Spine Q e f o) (plus : hg_plus Q e f A B C)
    (au : hg_scale Q e f a A U) (bv : hg_scale Q e f a B V)
    (cw : hg_scale Q e f a C W) : hg_plus Q e f U V W :=
  ⟨p.left_dist plus.1 au.1 bv.1 cw.1,p.left_dist plus.2.1 au.2.1 bv.2.1 cw.2.1,
    p.left_dist plus.2.2 au.2.2 bv.2.2 cw.2.2⟩

/-- After independent rescalings, the two components both scale by the
factor used on the input. The new coefficient j satisfies jb=ak. -/
theorem hg_scale_projection (p : Spine Q e f o)
    (proj : hg_project Q e f o s A B U W k)
    (ac : hg_scale Q e f a A C) (bv : hg_scale Q e f b B V) (nb : ¬ Origin Q b)
    {L M : X × X × X} (ul : hg_scale Q e f a U L) (wm : hg_scale Q e f a W M) :
    ∃ j, hg_project Q e f o s C V L M j := by
  have ra := (product_axes ac.1).1
  have rb := (product_axes bv.1).1
  obtain ⟨_,ak⟩ := p.product ra (product_axes proj.2.1.1).1
  obtain ⟨j,rj,jb,_⟩ := p.divide_right rb nb (product_axis ak)
  obtain ⟨T,jt,_⟩ := hg_scale_exists p rj (hg_scaled_valid bv).2
  have eq := hg_scale_unique p (hg_scale_twice p bv jt jb) (hg_scale_twice p proj.2.1 wm ak)
  subst T
  obtain ⟨_,bd⟩ := adjoint_exists p rb
  have lb := hg_mul_left p proj.1 ul (p.times_zero_right ra)
  have lv := hg_mul_right p (hg_scaled_valid ul).2 lb bv bd (p.times_zero_left bd.1)
  exact ⟨j,lv,jt,hg_scale_add p proj.2.2 wm ul ac⟩

theorem hg_scale_read (p : Spine Q e f o) (comm : Abelian Q e f)
    (ac : hg_scale Q e f a A C) (bv : hg_scale Q e f b B V)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (reading : hg_read Q e f o s A B q t) :
    hg_read Q e f o s C V q t := by
  obtain ⟨u,v,U,W,k,r,m,aa,bb,nu,nv,proj,uu,ww,qu,tu⟩ := reading
  have ra := (product_axes ac.1).1
  obtain ⟨L,ul,_⟩ := hg_scale_exists p ra (hg_retained_valid p proj.2.2)
  obtain ⟨M,wm,_⟩ := hg_scale_exists p ra (hg_scaled_valid proj.2.1).2
  obtain ⟨_,proj'⟩ := hg_scale_projection p proj ac bv nb ul wm
  obtain ⟨_,vv,nv'⟩ := hg_nonnull p comm bb bv nv nb
  obtain ⟨_,ad⟩ := adjoint_exists p ra
  obtain ⟨_,factor⟩ := p.product ra ad.1
  have rf := product_axis factor
  have nf := p.product_nonzero na (ad.live p na) factor
  obtain ⟨_,uf⟩ := p.product (product_axes qu).2 rf
  obtain ⟨_,rf'⟩ := p.product (product_axis qu) rf
  obtain ⟨_,mf⟩ := p.product (product_axis tu) rf
  exact ⟨_,_,L,M,_,_,_,hg_scaled_norm p comm aa ac ad factor uf,vv,
    p.product_nonzero nu nf uf,nv',proj',hg_scaled_norm p comm uu ul ad factor rf',
    hg_scaled_norm p comm ww wm ad factor mf,hg_chain p qu uf rf',hg_chain p tu uf mf⟩

/-- Both normalized readings and their domain depend only on the two
projective classes, without requiring any quotient construction. -/
theorem hg_rescaling (p : Spine Q e f o) (comm : Abelian Q e f)
    (ac : hg_scale Q e f a A C) (bv : hg_scale Q e f b B V)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) :
    hg_read Q e f o s A B q t ↔ hg_read Q e f o s C V q t := by
  obtain ⟨_,nx,ca⟩ := hg_scale_reverse p ac na
  obtain ⟨_,ny,vb⟩ := hg_scale_reverse p bv nb
  exact ⟨hg_scale_read p comm ac bv na nb,hg_scale_read p comm ca vb nx ny⟩

#print axioms hg_scale_twice
#print axioms hg_scale_reverse
#print axioms hg_scale_add
#print axioms hg_scale_projection
#print axioms hg_scale_read
#print axioms hg_rescaling

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
