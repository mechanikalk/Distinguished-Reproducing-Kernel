import BXzReturn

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- If a positive entry disappears when p is added to the exclusion,
    its index is p j. The old entry at j survives both old exclusions
    and equals p times the lost entry. Distinct losses use distinct j. -/
theorem bya_density_step (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hp : CountPrime Q e o p) (ps : am_mul Q e o p s d)
    (rp : IntrinsicSum Q r e p) (_hl : rc_count Q e o l)
    (data : BOData Q e o F)
    (pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → F i y → rc_count Q e o y)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      F i y → am_mul Q e o i y l)
    (base : BOScan Q e o (BSpRough Q e o s (BSpRough Q e o t F)) o n x)
    (cut : BOScan Q e o (BSpRough Q e o d (BSpRough Q e o t F)) o n y)
    (rx : am_mul Q e o r x a) (py : am_mul Q e o p y b) : Within Q e o a b := by
  have raw := bsp_rough_data w data ht nt
  have old := bsp_rough_data w raw hs ns
  have next := bsp_rough_data w raw (count_mul w hp.1 hs ps) (aq_live w ps hp.2.1 ns)
  obtain ⟨_,px,_⟩ := am_total w (cd_axis w hp.1) x
  obtain ⟨_,bx⟩ := (an_group w).reversible.toProbeSum.total b x
  refine be_skip w (ad_right w (an_group w) rp rx am_one_left px) bx ?_
  refine bws_pack (R:=fun i j => am_mul Q e o p j i) w next old old ?_
    hp.1 cut base base ?_ (fun _ _ _ _ pa pb ab => am_congr w pa pb am_refl ab) py px bx
  · rintro i u hi ni (⟨_,uo⟩|⟨_,⟨_,uo⟩|⟨_,iu⟩⟩)
    · exact rc_null uo
    · exact rc_null uo
    exact pos i u hi ni iu
  intro i u v hi ni lim iu iv
  have same : SameRow Q v u → Within Q e o v u :=
    fun vu => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr vu⟩
  have test := bsp_avoid_more w hp hs ps i
  rcases iu with ⟨no,uo⟩|⟨yes,hit⟩
  · rcases iv with ⟨_,vo⟩|⟨si,⟨_,vo⟩|⟨ti,iv⟩⟩
    · exact .inl (same (am_trans vo (am_rev uo)))
    · exact .inl (same (am_trans vo (am_rev uo)))
    obtain ⟨j,hj,pj⟩ := (cd_decide w hp.1 hi).resolve_right
      (fun miss => no (test.mpr ⟨si,miss⟩))
    have nj := fun jo => ni ((am_zero w pj).mpr (.inr jo))
    have ji : CountDvd Q e o j i := ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩
    have jn := within_trans w (divisor_within w hj ni ji) lim
    have sj : BSpAvoid Q e o s j := fun q hq qj => si q hq (cd_trans w qj ji)
    have tj : BSpAvoid Q e o t j := fun q hq qj => ti q hq (cd_trans w qj ji)
    refine .inr ⟨j,hj,nj,jn,pj,?_⟩
    intro a b c d ja pu pv ba
    have row := ((ja.resolve_left (fun h => h.1 sj)).2.resolve_left (fun h => h.1 tj)).2
    have jc := bhc_assoc w (aq_comm w pj (cd_axis w hj)) pv (rule i v hi ni lim iv)
    have ca := (am_cancel w nj jc (rule j a hj nj jn row)).mpr am_refl
    have ad := (rc_add_zero w ((am_zero w pu).mpr (.inr uo))).mp (an_swap w ba)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans ca ad)⟩
  exact .inl (same (old.2.2 i i v u hi ni am_refl iv (.inr ⟨(test.mp yes).1,hit⟩)))

#print axioms bya_density_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
