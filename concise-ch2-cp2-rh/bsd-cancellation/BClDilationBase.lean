import BObReturn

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

/-- Multiplication of an input by a fixed count changes the sign
    and does not decrease the magnitude. Either sign can represent zero. -/
def BClFlip (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (d : X) : Prop :=
  ∀ m n x y, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o d m n →
    G m x → G n y →
    (∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ rc_count Q e o y ∧ Within Q e o u y) ∨
    (∃ u, rc_count Q e o u ∧ IntrinsicSum Q y u o ∧ rc_count Q e o x ∧ Within Q e o x u)

/-- The middle coefficient in the prime recurrence is multiplied by
    the blank reading. This works even if the input already contains p. -/
theorem bcl_flip (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (pp : am_mul Q e o p p d) :
    ∀ m n x y, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o d m n →
      BUCoeff Q e o A B h m x → BUCoeff Q e o A B h n y →
      ∃ u, am_mul Q e o p x u ∧ IntrinsicSum Q u y o := by
  intro m n x y hm nm dm mx ny
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  obtain ⟨a,ha,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨b,ab⟩ := (bu_data w law).1 a ha (aq_live w pm hp.2.1 nm)
  obtain ⟨u,v,px,ob,yu⟩ := be_column_pair w law hp keep blank hm pm
    (bhc_assoc w pp pm dm) mx ab ny
  exact ⟨u,px,an_swap w ((ag_rows w am_refl am_refl
    ((am_zero w ob).mpr (.inl am_refl))).mp yu)⟩

/-- The balance p x + y = t reverses sign when t lies between
    zero and x for nonnegative x. For a negative x only t ≥ 0 is needed. -/
theorem bcl_compare (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : Whole Q e o x) (ht : rc_count Q e o t)
    (tx : rc_count Q e o x → Within Q e o t x)
    (px : am_mul Q e o p x u) (uy : IntrinsicSum Q u y t) :
    (∃ a, rc_count Q e o a ∧ IntrinsicSum Q x a o ∧ rc_count Q e o y ∧ Within Q e o a y) ∨
    (∃ a, rc_count Q e o a ∧ IntrinsicSum Q y a o ∧ rc_count Q e o x ∧ Within Q e o x a) := by
  have grp := an_group w
  rcases hx with hx|⟨a,ha,ax⟩
  · obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
    have nr := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w rp)))
    obtain ⟨i,_,rx⟩ := cd_mul w hr hx
    have xi := be_mono w hx (be_pos w hr nr) (am_one_right w (cd_axis w hx))
      (aq_comm w rx (cd_axis w hx))
    obtain ⟨b,hb,tb⟩ := within_trans w (tx hx) xi
    obtain ⟨a,ya⟩ := grp.reversible.onto y o
    obtain ⟨v,bx⟩ := grp.reversible.toProbeSum.total b x
    have tv := az_rotate w tb bx (ad_right w grp rp rx am_one_left px)
    have va := grp.cancel tv (ro_back w uy ya) am_refl
    exact .inr ⟨a,count_move w (count_add w hb hx bx) va,ya,hx,
      b,hb,(ag_rows w am_refl am_refl va).mp (an_swap w bx)⟩
  obtain ⟨i,hi,pa⟩ := cd_mul w hp.1 ha
  have iu := ag_distrib w ax pa px (am_zero_right w (cd_axis w hp.1))
  have ti := ro_back w (an_swap w uy) (an_swap w iu)
  have ai := be_mono w ha (be_pos w hp.1 hp.2.1) (am_one_right w (cd_axis w ha))
    (aq_comm w pa (cd_axis w ha))
  exact .inl ⟨a,ha,an_swap w ax,count_add w ht hi ti,within_trans w ai ⟨t,ht,an_swap w ti⟩⟩

theorem bcl_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (pp : am_mul Q e o p p d) :
    BClFlip Q e o (BUCoeff Q e o A B h) d := by
  intro m n x y hm nm dm mx ny
  obtain ⟨u,px,uy⟩ := bcl_flip w hA hB mask hp keep blank pp m n x y hm nm dm mx ny
  exact bcl_compare w hp ((bu_reading w hA hB mask).1.2.1 m x hm nm mx) (rc_null am_refl)
    (fun hx => ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩) px uy

#print axioms BClFlip
#print axioms bcl_flip
#print axioms bcl_compare
#print axioms bcl_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
