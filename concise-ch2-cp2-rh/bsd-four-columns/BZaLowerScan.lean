import BZaRows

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

/-- Only the entries from d onwards must contribute at least c.
    Earlier entries need only be nonnegative. -/
theorem bza_lower_from (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (hl : rc_count Q e o l) (ld : IntrinsicSum Q l d p) (lc : am_mul Q e o l c r)
    (law : ∀ x a, rc_count Q e o x → Smaller Q e o x p → F x a →
      rc_count Q e o a ∧ (Within Q e o d x → Within Q e o c a))
    (read : BYzSum Q e o p F b) : rc_count Q e o b ∧ Within Q e o r b := by
  have grp := an_group w
  have hold : rc_count Q e o b ∧ ∀ j t, rc_count Q e o j → IntrinsicSum Q j d p →
      am_mul Q e o j c t → Within Q e o t b := by
    refine read (fun n s => Within Q e o n p → rc_count Q e o s ∧
      ∀ j t, rc_count Q e o j → IntrinsicSum Q j d n →
        am_mul Q e o j c t → Within Q e o t s) ?_ ?_ (bo_inside w)
    · intro n s no so _
      refine ⟨rc_null so,?_⟩
      intro j t hj jd jc
      have jo := (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hd)
        ((ag_rows w am_refl am_refl no).mp jd)).1
      have to' := (am_zero w jc).mpr (.inl jo)
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans to' (am_rev so))⟩
    intro n m s y hn prev nm step mp
    obtain ⟨_,a,⟨x,xm,xa⟩,sa⟩ :=
      step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ hn nm) am_refl))
    have nx := rc_injective w nm xm am_refl
    obtain ⟨ha,cost⟩ := law x a (count_move w hn nx)
      (bh_up w ⟨e,count_one w,am_one_live w,xm⟩ mp) xa
    obtain ⟨hs,earlier⟩ := prev (within_trans w ⟨e,count_one w,nm⟩ mp)
    have hy := count_add w hs ha sa
    refine ⟨hy,?_⟩
    intro j t hj jd jc
    rcases rc_cases hj with jo|⟨i,hi,ij⟩
    · have to' := (am_zero w jc).mpr (.inl jo)
      exact ⟨y,hy,an_swap w ((rc_add_zero w to').mpr am_refl)⟩
    obtain ⟨q,di⟩ := grp.reversible.toProbeSum.total d i
    have qm := (rc_add_step w ij di).mp (an_swap w jd)
    have dn := (ag_rows w am_refl am_refl (rc_injective w qm nm am_refl)).mp di
    have dx := (ag_rows w am_refl am_refl nx).mp dn
    obtain ⟨u,_,ic⟩ := cd_mul w hi hc
    exact bds_harmonic_add w (earlier i u hi (an_swap w dn) ic)
      (cost ⟨i,hi,dx⟩) (ad_right w grp ij ic am_one_left jc) sa
  exact ⟨hold.1,hold.2 l r hl ld lc⟩

theorem bza_lower (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (pc : am_mul Q e o p c r)
    (law : ∀ x a, rc_count Q e o x → Smaller Q e o x p → F x a →
      rc_count Q e o a ∧ Within Q e o c a)
    (read : BYzSum Q e o p F b) : rc_count Q e o b ∧ Within Q e o r b := by
  have hp : rc_count Q e o p := read (fun n _ => rc_count Q e o n)
    (fun _ _ no _ => rc_null no) (fun _ _ _ _ hn _ nm _ => rc_succ hn nm)
  refine bza_lower_from w hc (rc_null am_refl) hp ((rc_add_zero w am_refl).mpr am_refl)
    pc ?_ read
  intro x a hx xp xa
  have hit := law x a hx xp xa
  exact ⟨hit.1,fun _ => hit.2⟩

theorem bza_rest (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hl : rc_count Q e o l)
    (le : IntrinsicSum Q l e p) (lc : am_mul Q e o l c r)
    (law : ∀ x a, rc_count Q e o x → Smaller Q e o x p → F x a →
      rc_count Q e o a ∧ (¬ SameRow Q x o → Within Q e o c a))
    (read : BYzSum Q e o p F b) : rc_count Q e o b ∧ Within Q e o r b := by
  refine bza_lower_from w hc (count_one w) hl le lc ?_ read
  intro x a hx xp xa
  have hit := law x a hx xp xa
  refine ⟨hit.1,?_⟩
  rintro ⟨d,hd,ed⟩
  exact hit.2 (roc_live w hd (an_swap w ed))

/-- A nonnegative scan dominates the value at any of its positions. -/
theorem bza_at (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (xp : Smaller Q e o x p) (pos : ∀ x a, rc_count Q e o x → F x a → rc_count Q e o a)
    (hit : F x a) (data : BYzData Q e o F) (read : BYzSum Q e o p F b) :
    rc_count Q e o b ∧ Within Q e o a b := by
  have grp := an_group w
  have hold : rc_count Q e o b ∧ (Smaller Q e o x p → Within Q e o a b) := by
    refine read (fun n s => rc_count Q e o s ∧
      (Smaller Q e o x n → Within Q e o a s)) ?_ ?_
    · intro n s no so
      refine ⟨rc_null so,?_⟩
      rintro ⟨d,hd,nd,xd⟩
      exact (nd (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
        ((ag_rows w am_refl am_refl no).mp xd)).2).elim
    intro n m s y hn prev nm step
    obtain ⟨_,v,⟨t,tm,tv⟩,sv⟩ :=
      step.resolve_right (fun miss => miss.1 (cd_zero w (rc_succ hn nm) am_refl))
    have hv := pos t v (count_move w hn (rc_injective w nm tm am_refl)) tv
    refine ⟨count_add w prev.1 hv sv,?_⟩
    intro xm
    rcases hs_row_cases w x t with xt|ne
    · have va := am_rev (data.2.2 x t a v hx xt hit tv)
      exact ⟨s,prev.1,(ag_rows w va am_refl am_refl).mp (an_swap w sv)⟩
    obtain ⟨j,xj⟩ := grp.reversible.toProbeSum.total x e
    have jn := bqh_back w nm (bcv_less w xm xj)
      (fun jm => ne (rc_injective w xj tm jm))
    exact within_trans w (prev.2 (bh_up w ⟨e,count_one w,am_one_live w,xj⟩ jn)) ⟨v,hv,sv⟩
  exact ⟨hold.1,hold.2 xp⟩

#print axioms bza_lower_from
#print axioms bza_lower
#print axioms bza_rest
#print axioms bza_at

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
