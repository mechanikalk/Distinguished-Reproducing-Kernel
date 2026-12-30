import AbcOccurrenceProduct
import AbcOccurrenceRealize
import AbcOccurrenceFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Compare the generator of all occurrence motions with the
    independently selected radical and the complementary part u. -/
def AbcOccurrenceData (Q : X → X → Prop) (e o n r u g h : X) : Prop :=
  AbcRadical Q e o n r ∧ rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ am_mul Q e o r u n ∧
  AbcOccurrenceMotion Q e o n g ∧ (¬ SameRow Q g o) ∧
  (∀ d, rc_count Q e o d → (AbcOccurrenceMotion Q e o n d ↔ CountDvd Q e o g d)) ∧
  AbcOccurrenceFactor Q e o n r h ∧ (¬ SameRow Q h o) ∧ am_mul Q e o u h g ∧
  ∀ t, rc_count Q e o t → AbcOccurrenceCover Q e o n t → CountDvd Q e o h t

theorem abc_occurrence_data (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (rad : AbcRadical Q e o n r) :
    ∃ u g h, AbcOccurrenceData Q e o n r u g h := by
  obtain ⟨u,hu,nu,ru,_⟩ := abc_repeat w hn nn rad
  obtain ⟨g,move,gen⟩ := abc_occurrence_principal w hn nn
  obtain ⟨h,hh,uh⟩ := abc_occurrence_forced w rad hu ru move
  have factor := abc_occurrence_factor w rad hu nu ru move gen hh uh
  have div : ∀ t, rc_count Q e o t → AbcOccurrenceCover Q e o n t → CountDvd Q e o h t := by
    intro t ht cover
    obtain ⟨v,hv,ut⟩ := cd_mul w hu ht
    exact abc_dvd_cancel w nu uh ut ((gen v hv).mp
      (abc_occurrence_realize w hn nn ne rad hu ru ht cover ut)) hh
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨x,hx,px⟩ := pn
  obtain ⟨j,jm⟩ := tally_exists w (hit_weight w p) hn nn
  obtain ⟨d,hd,jx⟩ := cd_mul w (tally_output w (hit_weight w p) jm) hx
  have nj := (multiplicity_support w hp jm).mp ⟨x,hx,px⟩
  have nx : ¬ SameRow Q x o := fun xo => nn ((am_zero w px).mpr (.inr xo))
  obtain ⟨_,_,gm⟩ := (gen d hd).mp ⟨hd,fun _ _ step _ _ => step d ⟨p,j,x,hp,jm,hx,px,jx⟩⟩
  have ng : ¬ SameRow Q g o := fun go => aq_live w jx nj nx ((am_zero w gm).mpr (.inl go))
  exact ⟨u,g,h,rad,hu,nu,ru,move,ng,gen,factor,fun ho => ng ((am_zero w uh).mpr (.inr ho)),uh,div⟩

theorem abc_occurrence_unique (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (left : AbcOccurrenceData Q e o n r u g h)
    (right : AbcOccurrenceData Q e o n s v a b) :
    SameRow Q r s ∧ SameRow Q u v ∧ SameRow Q g a ∧ SameRow Q h b := by
  obtain ⟨rad,_,_,ru,move,_,gen,factor,_⟩ := left
  obtain ⟨rad',_,_,sv,other,_,gen',factor',_⟩ := right
  have rs := abc_radical_unique w rad rad' am_refl
  have rv := am_move w sv (am_rev rs) am_refl am_refl
  have uv := (am_cancel w ((abc_radical_iff w hn nn).mp rad).2.1 ru rv).mpr am_refl
  have ga := cd_antisymm w ((gen a other.1).mp other) ((gen' g move.1).mp move)
  have rb : AbcOccurrenceFactor Q e o n r b := by
    refine ⟨factor'.1,?_⟩
    intro d hd
    constructor
    · intro db p j x y hp jm hx px jx
      exact (factor'.2 d hd).mp db p j x y hp jm hx (am_move w px am_refl am_refl rs) jx
    intro all
    exact (factor'.2 d hd).mpr fun p j x y hp jm hx px jx =>
      all p j x y hp jm hx (am_move w px am_refl am_refl (am_rev rs)) jx
  exact ⟨rs,uv,ga,abc_occurrence_factor_unique w factor rb⟩

/-- The correction h is bounded by any positive common multiple,
    so h^k ≤ H n holds simultaneously for every nonunit n. -/
theorem abc_occurrence_loss (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ H, rc_count Q e o H ∧ (¬ SameRow Q H o) ∧ ∀ n r u g h x y,
      rc_count Q e o n → (¬ SameRow Q n o) → AbcOccurrenceData Q e o n r u g h →
      rpow_at Q e o h k x → am_mul Q e o H n y → Within Q e o x y := by
  obtain ⟨H,hH,nH,all⟩ := abc_occurrence_uniform w hk nk
  refine ⟨H,hH,nH,?_⟩
  rintro n r u g h x y hn nn ⟨_,_,_,_,_,_,_,factor,_,_,div⟩ hx Hy
  obtain ⟨t,X',Y,ht,nt,cover,tk,HY,X'Y⟩ := all n hn nn
  have hle := divisor_within w factor.1 nt (div t ht cover)
  obtain ⟨b,hb,xb⟩ := X'Y
  exact within_trans w (abc_power_mono w factor.1 ht hle hx tk)
    ⟨b,hb,(ag_rows w am_refl am_refl (am_congr w HY Hy am_refl am_refl)).mp xb⟩

#print axioms AbcOccurrenceData
#print axioms abc_occurrence_data
#print axioms abc_occurrence_unique
#print axioms abc_occurrence_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
