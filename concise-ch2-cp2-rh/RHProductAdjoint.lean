import RHIntervalReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}

variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S H J : (X × X) → (X × X) → Prop}

/-- Chain performs its left argument first. Adjoint tests reverse that order. -/
theorem form_adjoint_chain (rh : FormAdjoint Q e o sign R H) (sj : FormAdjoint Q e o sign S J) :
    FormAdjoint Q e o sign (Chain R S) (Chain J H) := by
  rintro U V W Z t ⟨C,uc,cv⟩ ⟨E,we,ez⟩
  exact (sj C V W E t cv we).trans (rh U C E Z t uc ez)

theorem projector_self (w : rw_marked Q e o f M D P) :
    FormAdjoint Q e o sign (Projector Q e o sign A) (Projector Q e o sign A) :=
  fun _ _ _ _ _ p q => projector_adjoint w p q _

theorem product_adjoint (w : rw_marked Q e o f M D P) :
    FormAdjoint Q e o sign (Chain (Projector Q e o sign A) (Projector Q e o sign B))
      (Chain (Projector Q e o sign B) (Projector Q e o sign A)) :=
  form_adjoint_chain (projector_self w) (projector_self w)

/-- Adjoint graphs of the same everywhere-defined map agree on their
    common domain. The frame separates homogeneous test outputs. -/
theorem form_adjoint_single (w : rw_marked Q e o f M D P) (all : hs_defined Q e R)
    (rh : FormAdjoint Q e o sign R H) (rj : FormAdjoint Q e o sign R J)
    (rv : Aligned Q e V.1) (rz : Aligned Q e Z.1) (uv : H U V) (uz : J U Z) :
    SameRow Q V.1 Z.1 ∧ SameRow Q V.2 Z.2 := by
  obtain ⟨_,_,vc⟩ := hp_resolve w rv V.2
  obtain ⟨_,_,zc⟩ := hp_resolve w rz Z.2
  have eq := hp_separate w (sign:=sign) vc zc (by
    intro C x i j cx vi zj
    obtain ⟨Y,cy⟩ := all (C.1,x) cx.1.1
    exact hs_unique w ((rh (C.1,x) Y U V i cy uv).mpr vi) ((rj (C.1,x) Y U Z j cy uz).mpr zj))
  exact ⟨eq.1.1,eq.2⟩

/-- The two projectors may have zero mixed entry. Only their own
    diagonals must be live. This argument works on both signs. -/
theorem product_self_iff (w : rw_marked Q e o f M D P)
    (aa : hs_form Q e o sign A A a) (na : ¬ SameRow Q a o)
    (bb : hs_form Q e o sign B B b) (nb : ¬ SameRow Q b o) :
    let T := Chain (Projector Q e o sign A) (Projector Q e o sign B)
    FormAdjoint Q e o sign T T ↔ ProjectorsCommute Q e o sign A B := by
  have rev := product_adjoint (A:=A) (B:=B) (sign:=sign) w
  constructor
  · intro adj U V Z uv uz
    exact form_adjoint_single w (projector_pair_defined w aa na bb nb) adj rev
      (projector_pair_out w uv) (projector_pair_out w uz) uv uz
  intro comm U V W Z t uv wz
  have rw : Aligned Q e W.1 := by
    obtain ⟨_,⟨_,_,_,_,_,wa,_⟩,_⟩ := wz
    exact (hs_args w wa).1
  obtain ⟨E,we⟩ := projector_pair_defined w bb nb aa na W rw
  obtain ⟨ze,ze'⟩ := comm W Z E wz we
  exact (rev U V W E t uv we).trans
    ⟨fun h => hs_move w h am_refl am_refl (am_rev ze) (am_rev ze'),
      fun h => hs_move w h am_refl am_refl ze ze'⟩

/-- Both scalar readings are fixed by the adjoint on every signed
    pair in the domain, with no commutation hypothesis. -/
theorem product_read_real (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign a x b y q t) :
    am_star Q e o q q ∧ am_star Q e o t t := by
  obtain ⟨⟨_,_,_,_,ab,ba,aa,bb,_,_,cd,ij,nj,tj⟩,sum⟩ :=
    (gram_read (A₁:=(a,x)) (A₂:=(b,y)) w).mp read
  have ii := ac_star_product w (hs_adjoint w ab ba) (hs_adjoint w ba ab) cd
    (aq_comm w cd (hs_axis w ba))
  have jj := ac_star_product w (hs_adjoint w aa aa) (hs_adjoint w bb bb) ij ij
  obtain ⟨_,_,ts,_⟩ := am_star_total w (ad_axis w tj)
  have rj := am_closed w ij (hs_axis w bb)
  have st := (am_cancel w nj (aq_comm w (mul_star w tj ts jj ii) rj) (aq_comm w tj rj)).mpr am_refl
  have tt := am_star_move w ts am_refl st
  exact ⟨ro_difference w tt am_star_one (an_swap w sum),tt⟩

/-- P_A P_B = t R_{A,B} on actual outputs, where t is the normalized
    two-point reading. The rightmost projector acts first. -/
theorem product_oblique_scale (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign A.1 A.2 B.1 B.2 q t)
    (one : Oblique Q e o sign A B U V)
    (two : Chain (Projector Q e o sign B) (Projector Q e o sign A) U W) :
    hs_smul Q e o t V W := by
  obtain ⟨⟨c,d,a,b,ab,ba,aa,bb,m,n,cd,prod,nn,tn⟩,_⟩ :=
    (gram_read (A₁:=A) (A₂:=B) w).mp read
  obtain ⟨E,first,second⟩ := two
  have copy := one
  obtain ⟨_,_,_,_,_,ub,_⟩ := copy
  obtain ⟨_,k,kc,ka⟩ := (oblique_at w ab ub).mp one
  obtain ⟨_,i,ib,ib'⟩ := (projector_at w bb ub).mp first
  obtain ⟨l,id',_⟩ := am_total w (ad_axis w ib) d
  obtain ⟨_,j,ja,ja'⟩ := (projector_at w aa (hs_first w ba ib'.1 ib'.2 id')).mp second
  obtain ⟨r,bd,_⟩ := am_total w (hs_axis w bb) d
  obtain ⟨z,ir,_⟩ := am_total w (ad_axis w ib) r
  have hd := am_compose w ib bd ir
  have lb := am_compose w id' (aq_comm w bd (hs_axis w ba)) ir
  obtain ⟨_,km,_⟩ := am_total w (ad_axis w kc) m
  obtain ⟨_,jn,_⟩ := am_total w (ad_axis w ja) n
  have kz := am_move w km am_refl am_refl (am_rev (am_assoc w kc cd hd km))
  have jz := am_move w jn am_refl am_refl (am_rev (am_assoc w ja prod lb jn))
  obtain ⟨_,kt,_⟩ := am_total w (ad_axis w kc) t
  have rn := am_closed w prod (hs_axis w bb)
  have eq := (am_cancel w nn (aq_comm w (am_compose w kt tn kz) rn) (aq_comm w jz rn)).mpr am_refl
  exact carrier_factor w (aq_comm w (am_move w kt am_refl am_refl eq) (ad_axis w tn)) ka ja'

#print axioms form_adjoint_chain
#print axioms projector_self
#print axioms product_adjoint
#print axioms form_adjoint_single
#print axioms product_self_iff
#print axioms product_read_real
#print axioms product_oblique_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
