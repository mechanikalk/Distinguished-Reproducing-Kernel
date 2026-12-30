import RHSpectralVolume


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

theorem spectral_compact (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o true A A i) : ro_real_square Q e o i := by
  obtain ⟨_,h,r⟩ := aa
  exact ro_transport w (compact_square w h) r

theorem spectral_strict (w : rw_marked Q e o f M D P)
    (pi : ro_positive Q e o i) (pj : ro_positive Q e o j)
    (ij : am_mul Q e o i j t) : ro_positive Q e o t :=
  ⟨ro_product w pi.1 pj.1 ij,fun z => pj.2 (((am_zero w ij).mp z).resolve_left pi.2)⟩

/-- Orthogonal negative directions of the manuscript form would be
    orthogonal interior vectors in the internal convention. -/
theorem spectral_negative (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o false A A i) (bb : GramEntry Q e o false B B j)
    (ip : IntrinsicSum Q i p o) (jq : IntrinsicSum Q j q o)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q)
    (ab : hs_form Q e o false A B o) : False := by
  obtain ⟨x,xx,xi⟩ := aa
  obtain ⟨y,yy,yj⟩ := bb
  have px := an_unique w ip (an_swap w xi)
  have qy := an_unique w jq (an_swap w yj)
  have posx : ro_positive Q e o x :=
    ⟨ro_transport w pp.1 px,fun h => pp.2 (am_trans px h)⟩
  have posy : ro_positive Q e o y :=
    ⟨ro_transport w pq.1 qy,fun h => pq.2 (am_trans qy h)⟩
  exact ball_lift_live w xx posx (packet_exclusion w yy posy ab xx posx.1).1

/-- Cancelling two signs in a product uses only distributivity. -/
theorem spectral_even (w : rw_marked Q e o f M D P)
    (ip : IntrinsicSum Q i p o) (jq : IntrinsicSum Q j q o)
    (rj : Aligned Q e j) (pp : ro_positive Q e o p) (pq : ro_positive Q e o q)
    (ij : am_mul Q e o i j t) : ro_positive Q e o t := by
  have rp := am_star_axis w (ro_self w pp.1)
  obtain ⟨u,ju,_⟩ := am_total w rj p
  obtain ⟨v,pv,_⟩ := am_total w rp q
  have tu := ag_distrib w ip (aq_comm w ij rj) ju (am_zero_right w rj)
  have uv := ag_distrib w jq (aq_comm w ju rp) pv (am_zero_right w rp)
  have vt := an_unique w uv (an_swap w tu)
  have pos := spectral_strict w pp pq pv
  exact ⟨ro_transport w pos.1 vt,fun h => pos.2 (am_trans vt h)⟩

/-- Three positive directions in the manuscript convention would give a
    negative product of three internal diagonals. The volume identity
    forces that product to be a square. -/
theorem spectral_positive (w : rw_marked Q e o f M D P)
    (aa : GramEntry Q e o false A A i) (bb : GramEntry Q e o false B B j)
    (cc : GramEntry Q e o false C C k)
    (pi : ro_positive Q e o i) (pj : ro_positive Q e o j) (pk : ro_positive Q e o k)
    (ab : hs_form Q e o false A B o) (ac : hs_form Q e o false A C o)
    (bc : hs_form Q e o false B C o) : False := by
  obtain ⟨x,xx,xi⟩ := aa
  obtain ⟨y,yy,yj⟩ := bb
  obtain ⟨z,zz,zk⟩ := cc
  obtain ⟨t,xy,_⟩ := am_total w (hs_axis w xx) y
  obtain ⟨_,zt,_⟩ := am_total w (hs_axis w zz) t
  have pos := spectral_even w xi yj (hs_axis w yy) pi pj xy
  have norm := spectral_product w xx yy zz ab ac bc xy zt
  have nonneg := ro_quot w pos.1 norm pos.2 zt
  exact pk.2 (ro_proper w nonneg pk.1 zk).2

#print axioms spectral_compact
#print axioms spectral_strict
#print axioms spectral_negative
#print axioms spectral_even
#print axioms spectral_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
