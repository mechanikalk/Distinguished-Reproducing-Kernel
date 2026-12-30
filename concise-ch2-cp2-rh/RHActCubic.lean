import RHActLinks

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- On the full carrier an inverse coefficient exchanges the
    argument and the answer. -/
theorem act_reciprocal (w : rw_marked Q e o f M D P)
    (inv : am_mul Q e o c b e) :
    ∀ p z, am_mul Q e o c p z ↔ am_mul Q e o b z p := by
  have solve {a d x y : X} (ad : am_mul Q e o a d e)
      (dy : am_mul Q e o d x y) : am_mul Q e o a y x := by
    obtain ⟨t,at',_⟩ := am_total w (ad_axis w ad) y
    have xt := am_assoc w ad dy am_one_left at'
    exact am_move w at' am_refl am_refl (am_rev xt)
  exact fun _ _ => ⟨solve (am_reverse w inv),solve inv⟩

/-- At the opposite of the first argument the two coefficients
    are reciprocal. Zero has the stipulated zero value on both sides. -/
theorem act_pair (w : rw_marked Q e o f M D P) (k : ∀ x y a, K x y a ↔ ac_compact Q e o x y a)
    (l : ∀ x y a, L x y a ↔ ac_partner Q e o x y a)
    (xn : IntrinsicSum Q x n o) (xr : ap_value Q e o x y r) (shift : ac_shift Q e o r c) :
    K x y c ∧ ∃ b, L n y b ∧ ac_recip Q e o c b := by
  have kc := (k _ _ _).mpr ⟨r,xr,shift⟩
  obtain ⟨a,na,_⟩ := ap_total w n y
  obtain ⟨t,h⟩ := (an_group w).reversible.toProbeSum.total a r
  have to' := ap_unique w (ap_add w na xr (an_swap w xn) h) (ap_zero w y)
  have ar := (ag_rows w am_refl am_refl to').mp h
  obtain ⟨b,recip⟩ := ac_recip_total w ((compact_entries w k).1 x y c kc)
  exact ⟨kc,b,(l _ _ _).mpr ⟨a,r,c,na,ar,shift,recip⟩,recip⟩

/-- One coefficient c acts forward and backward. The pole branch
    is separate because the zero operator has no inverse. -/
theorem act_cubic_at (w : rw_marked Q e o f M D P) (k : ∀ x y a, K x y a ↔ ac_compact Q e o x y a)
    (l : ∀ x y a, L x y a ↔ ac_partner Q e o x y a)
    (xn : IntrinsicSum Q x n o) (xr : ap_value Q e o x y r) (shift : ac_shift Q e o r c) :
    (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)) := by
  have s := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)
  obtain ⟨kc,b,lb,inv⟩ := act_pair w k l xn xr shift
  have cell := act_cell s (ra_origin w)
  have second (p z : X) : CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o b p z :=
    (cell n y p z).2.trans (act_apply w (partner_entries w l).2.1 lb)
  refine ⟨fun p z => (cell x y p z).1.trans (act_apply w (compact_entries w k).2.1 kc),?_⟩
  rcases inv with ⟨co,bo⟩|m
  · refine .inl ⟨co,fun p z => (second p z).trans ?_⟩
    exact ⟨fun h => (am_is_zero w).mpr ((am_zero w h).mpr (.inl bo)),
      fun h => .inl ⟨bo,(am_is_zero w).mp h⟩⟩
  exact .inr ⟨fun co => am_one_live w ((am_zero w m).mpr (.inl co)),
    fun p z => (second p z).trans (act_reciprocal w m z p).symm⟩

/-- Existence of the reading is proved for every pair. The rule
    then holds for every representation of the three intermediate rows. -/
theorem act_cubic (s : rax_solution Q e K L) :
    ∃ o, Origin Q o ∧
    (∀ x y, ∃ n r c, IntrinsicSum Q x n o ∧ ap_value Q e o x y r ∧ ac_shift Q e o r c) ∧
    ∀ x y n r c, IntrinsicSum Q x n o → ap_value Q e o x y r → ac_shift Q e o r c →
    (∀ p z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ am_mul Q e o c p z) ∧
    ((SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ Origin Q z) ∨
      (¬ SameRow Q c o ∧ ∀ p z, CellAction Q (CalSecond (Contact.Agree Q)) n y p z ↔ am_mul Q e o c z p)) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨o,ra_origin w,?_,fun _ _ _ _ _ => act_cubic_at w k l⟩
  intro x y
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨r,xr,_⟩ := ap_total w x y
  obtain ⟨c,h,_⟩ := ac_shift_total w xr.1
  exact ⟨n,r,c,xn,xr,h⟩

#print axioms act_reciprocal
#print axioms act_pair
#print axioms act_cubic_at
#print axioms act_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
