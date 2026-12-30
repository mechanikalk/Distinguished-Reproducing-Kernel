import RHEarlyReturn
import RHEarlyConjTest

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
variable {H G A B U V R S N T : X → X → Prop}


/-- The two distinct observations combine into one orbit.
    Its first return to the unit row is after four applications. -/
theorem early_cycle (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ ∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n := by
  have run := ((raw_whole sym loop).mp whole).1
  have balance := early_balance sym loop zero rot fe whole cover both slide oe
  refine ⟨?_,fun orbit => balance.mpr (early_orbit loop orbit)⟩
  intro diag
  obtain ⟨sep,move⟩ := balance.mp diag
  have phase := (early_distinction sym loop whole).mp sep
  have two := (early_interchange sym loop zero rot fe run cover both slide oe).mp move
  obtain ⟨D,i,j,n,p,ei,step,je,en,ij⟩ := axis_skew_motion sym loop zero rot fe run cover both
    slide oe phase
  obtain ⟨u,nu⟩ := p.1.1 n
  obtain ⟨r,orr⟩ := p.1.1 o
  have zr := (sc_origin p orr).mp zero
  have ro : SameRow Q r o := fun t => ⟨fun q => (zr t q).elim,fun q => (zero t q).elim⟩
  have uj := axis_sum_cancel_left sym loop zero rot fe run cover both
    (axis_sum_pair sym zero p en ei nu orr) ij ro
  obtain ⟨_,q,sat⟩ := hs_expand_common sym p
  exact ⟨_,i,n,j,repeat_paired.mpr q,sat _ _ _ ei am_refl,sat _ _ _ step am_refl,
    sat _ _ _ nu uj,sat _ _ _ je am_refl,fun h => two (axis_sum_move sym en am_refl (am_rev h) am_refl)⟩

/-- All growth stages can replace the single interchange in the
    criterion. The order distinction remains independently visible. -/
theorem early_growth_balance (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    (∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) ↔ (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∀ k : Nat,
      (∀ x, UnitStage Q e k x → UnitStage Q e (Nat.succ k) x) ∧
      ∃ x, Aligned Q e x ∧ ¬ Origin Q x ∧ UnitStage Q e (Nat.succ k) x ∧
        ∀ y, UnitStage Q e k y → ¬ SameRow Q x y) := by
  have run := ((raw_whole sym loop).mp whole).1
  have eq := (early_interchange sym loop zero rot fe run cover both slide oe).trans
    (early_growth sym loop zero rot fe run cover both slide oe)
  exact (early_balance sym loop zero rot fe whole cover both slide oe).trans
    ⟨fun h => ⟨h.1,eq.mp h.2⟩,fun h => ⟨h.1,eq.mpr h.2⟩⟩

#print axioms early_cycle
#print axioms early_growth_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
