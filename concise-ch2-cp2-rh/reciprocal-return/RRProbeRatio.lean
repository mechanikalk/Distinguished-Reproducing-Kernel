import RRProbe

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

/-- A comparison that respects every column. -/
def RRMultiplier (Q : X → X → Prop) (e o s t r : X) : Prop :=
  ∀ p a b, ap_value Q e o s p a → ap_value Q e o t p b → am_mul Q e o r a b

/-- Testing the column e is both necessary and sufficient. -/
theorem rr_multiplier (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (rt : Aligned Q e t) :
    RRMultiplier Q e o s t r ↔ am_mul Q e o r s t := by
  constructor
  · exact fun h => h e s t (ap_scalar w rs) (ap_scalar w rt)
  intro mul p a b sa tb
  obtain ⟨c,rc,_⟩ := am_total w (ad_axis w mul) a
  exact am_move w rc am_refl am_refl (ap_unique w (ap_linear w sa mul rc) tb)

/-- No scalar carries the blank row to its complement. The common
    readings there form the vertical relation with arbitrary second value. -/
theorem rr_probe_blank (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (so : SameRow Q s o) :
    SameRow Q t e ∧ (¬ ∃ r, RRMultiplier Q e o s t r) ∧
      ∀ a b, Aligned Q e a → Aligned Q e b → (RRShared Q e o s t a b ↔ SameRow Q a o) := by
  have te := (rc_add_zero w so).mp (an_swap w st)
  have rt := az_diff_axis w rs am_unit st
  refine ⟨te,?_,?_⟩
  · rintro ⟨r,h⟩
    have to' := (am_zero w ((rr_multiplier w rs rt).mp h)).mpr (.inr so)
    exact am_one_live w (am_trans (am_rev te) to')
  intro a b ra rb
  apply Iff.trans (rr_probe_cross w rs st ra rb)
  constructor
  · rintro ⟨c,ta,sb⟩
    have ac := am_congr w am_one_left ta (am_rev te) am_refl
    exact am_trans ac ((am_zero w sb).mpr (.inl so))
  intro ao
  exact ⟨o,am_move w (am_zero_right w rt) am_refl (am_rev ao) am_refl,
    am_move w am_zero_left (am_rev so) am_refl am_refl⟩

/-- Any scalar input has an output, and even arbitrary paired readings
    with that input give the same output row. -/
theorem rr_probe_output (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (live : ¬ SameRow Q s o)
    (mul : am_mul Q e o r s t) (ra : Aligned Q e a) :
    ∃ b, RRShared Q e o s t a b ∧ ∀ c, RRShared Q e o s t a c → SameRow Q c b := by
  obtain ⟨b,rb,unique⟩ := am_total w (ad_axis w mul) a
  exact ⟨b,(rr_probe_graph w rs live mul ra).mpr rb,
    fun _ h => unique _ ((rr_probe_graph w rs live mul ra).mp h)⟩

/-- The signed columns give the same comparison. Their cubed responses
    are carried by the cube of that comparison. -/
theorem rr_probe_signed_cube (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (td : IntrinsicSum Q t d s)
    (ea : IntrinsicSum Q e d a) (be : IntrinsicSum Q b d e)
    (mul : am_mul Q e o r s t) :
    am_mul Q e o r a b ∧ ∃ c x y, hs_cube Q e o r c ∧
      hs_cube Q e o a x ∧ hs_cube Q e o b y ∧ am_mul Q e o c x y := by
  have rr := ad_axis w mul
  have ra := an_sum_axis w rs rs (az_rotate w st td ea)
  have ab := (rr_probe_signed w st td ea be rr).mpr mul
  obtain ⟨i,ri,_⟩ := am_total w rr r
  obtain ⟨c,rc,_⟩ := am_total w rr i
  obtain ⟨j,aj,_⟩ := am_total w ra a
  obtain ⟨x,ax,_⟩ := am_total w ra j
  have cc : hs_cube Q e o r c := ⟨i,ri,rc⟩
  have xx : hs_cube Q e o a x := ⟨j,aj,ax⟩
  obtain ⟨y,cy,_⟩ := am_total w (am_closed w rc (am_closed w ri rr)) x
  exact ⟨ab,c,x,y,cc,xx,hs_cube_product w cc xx ab cy,cy⟩

/-- The live case includes uniqueness among all exact multipliers,
    the whole relation of common outputs and the reversed comparison
    when it exists. -/
def RRProbeRatio (Q : X → X → Prop) (e o s t r : X) : Prop :=
  am_mul Q e o r s t ∧ RRMultiplier Q e o s t r ∧
  (∀ v, RRMultiplier Q e o s t v → SameRow Q v r) ∧
  (∀ a b, Aligned Q e a → (RRShared Q e o s t a b ↔ am_mul Q e o r a b)) ∧
  (∀ a, Aligned Q e a → ∃ b, RRShared Q e o s t a b ∧
    ∀ c, RRShared Q e o s t a c → SameRow Q c b) ∧
  (NormAt Q e o r e ↔ Critical Q e o s) ∧
  (∀ d a b, IntrinsicSum Q t d s → IntrinsicSum Q e d a → IntrinsicSum Q b d e →
    (∀ v, Aligned Q e v → (am_mul Q e o v a b ↔ RRMultiplier Q e o s t v)) ∧
    am_mul Q e o r a b ∧ ∃ c x y, hs_cube Q e o r c ∧
      hs_cube Q e o a x ∧ hs_cube Q e o b y ∧ am_mul Q e o c x y) ∧
  (¬ SameRow Q t o → ∃ v, RRMultiplier Q e o t s v ∧ am_mul Q e o v r e)

theorem rr_probe_ratio (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : IntrinsicSum Q s t e) (live : ¬ SameRow Q s o) :
    ∃ r, RRProbeRatio Q e o s t r := by
  have rt := az_diff_axis w rs am_unit st
  obtain ⟨r,mul⟩ := ap_divide w rs rt live
  refine ⟨r,mul,(rr_multiplier w rs rt).mpr mul,?_,
    fun _ _ ra => rr_probe_graph w rs live mul ra,
    fun _ ra => rr_probe_output w rs live mul ra,rr_probe_critical w rs st live mul,?_,?_⟩
  · intro v h
    have vs := (rr_multiplier w rs rt).mp h
    exact (am_cancel w live (aq_comm w vs rs) (aq_comm w mul rs)).mpr am_refl
  · intro d a b td ea be
    exact ⟨fun v rv => Iff.trans (rr_probe_signed w st td ea be rv)
      (rr_multiplier w rs rt).symm,rr_probe_signed_cube w rs st td ea be mul⟩
  intro nt
  obtain ⟨v,back⟩ := ap_divide w rt rs nt
  exact ⟨v,(rr_multiplier w rt rs).mpr back,rr_probe_reverse w rs live mul back⟩

#print axioms RRMultiplier
#print axioms rr_multiplier
#print axioms rr_probe_blank
#print axioms rr_probe_output
#print axioms rr_probe_signed_cube
#print axioms RRProbeRatio
#print axioms rr_probe_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

