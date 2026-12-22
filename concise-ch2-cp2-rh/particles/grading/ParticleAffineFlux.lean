import ParticleOperatorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Read a blank outgoing coefficient directly from the two
    products in a flux step. The incoming coefficient may vanish. -/
theorem particle_flux_stop (w : rw_marked Q e o f M D₀ P)
    (cj : rc_count Q e o j) (kn : IntrinsicSum Q k e n)
    (jn : am_mul Q e o j n z) (flux : ZFlux Q e o l j k a b) :
    SameRow Q b o ↔ SameRow Q l z ∨ SameRow Q a o := by
  have rl : Aligned Q e l := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,la⟩ := flux
    exact ad_axis w la
  obtain ⟨_,_,_,_,_,jk,kr,jr,lq,qa,kv,vb⟩ := (zflux_iff w cj rl).mp flux
  have law := an_group w
  have tz := am_congr w jr jn am_refl (law.single kr kn)
  have nv := aq_live w kv (roc_live w cj jk) (roc_live w (rc_succ cj jk) kr)
  constructor
  · intro bo
    rcases (am_zero w qa).mp ((am_zero w vb).mpr (.inr bo)) with qo | ao
    · exact .inl (am_trans ((rc_add_zero w qo).mp lq) tz)
    exact .inr ao
  intro stop
  refine ((am_zero w vb).mp ((am_zero w qa).mpr ?_)).resolve_left nv
  rcases stop with lz | ao
  · exact .inl (law.cancel lq ((rc_add_zero w am_refl).mpr (am_trans lz (am_rev tz))) am_refl)
  exact .inr ao

/-- At the first two steps the products of the current count
    with its second successor are zero and three. A blank second
    coefficient propagates to the third. -/
theorem particle_affine_flux (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (flux : RadialFlux Q e o r t k l b c d) :
    ((SameRow Q c o ∧ SameRow Q d o) ↔ SameRow Q l o ∨ SameRow Q l t) ∧
      (SameRow Q b o ↔ SameRow Q l o) := by
  have start : rc_count Q e o o := rc_null am_refl
  have first := particle_flux_stop w start two am_zero_left flux.1
  have second := particle_flux_stop w (count_one w) three am_one_left flux.2.1
  have initial : SameRow Q b o ↔ SameRow Q l o :=
    ⟨fun bo => (first.mp bo).resolve_right (am_one_live w),fun lo => first.mpr (.inl lo)⟩
  refine ⟨⟨?_,?_⟩,initial⟩
  · rintro ⟨co,_⟩
    rcases second.mp co with lt | bo
    · exact .inr lt
    exact .inl (initial.mp bo)
  intro label
  have co : SameRow Q c o := by
    apply second.mpr
    rcases label with lo | lt
    · exact .inr (initial.mpr lo)
    exact .inl lt
  have cr := rc_succ (count_one w) two
  exact ⟨co,particle_flux_blank w four (roc_live w cr three)
    (roc_live w (rc_succ cr three) four) flux.2.2.1 co⟩

/-- At the unit-order response the first measured step has
    twice its value equal to the additive inverse of the unit.
    The first flux step alone fixes this scale. -/
theorem particle_half_step (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (flux : ZFlux Q e o l o e e b)
    (lt : SameRow Q l t) (tx : am_mul Q e o t x b) :
    IntrinsicSum Q x x g := by
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,_,_,_,_,_,eu,eb,om,ch,uh,le⟩ := flux
  have axis := ad_axis w tx
  have bh := (ag_rows w (am_congr w eb am_one_left am_refl am_refl) am_refl
    ((am_zero w om).mpr (.inl am_refl))).mp ch
  have vt := am_congr w le (am_one_right w axis) lt am_refl
  have hh := ad_right w law eu am_one_left am_one_left (am_move w uh am_refl am_refl vt)
  obtain ⟨_,bb⟩ := add b b
  have tb := raq_medial w (an_swap w bh) (an_swap w bh) hh bb (zero o).1
  obtain ⟨_,xx⟩ := add x x
  have tq := particle_merge w xx tx tx bb
  obtain ⟨_,tg,_⟩ := am_total w axis g
  have same := an_unique w tb (ag_distrib w neg (am_one_right w axis) tg (am_zero_right w axis))
  have nt := roc_live w (rc_succ (count_one w) two) three
  exact (ag_rows w am_refl am_refl ((am_cancel w nt tq tg).mpr same)).mp xx

#print axioms particle_flux_stop
#print axioms particle_affine_flux
#print axioms particle_half_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
