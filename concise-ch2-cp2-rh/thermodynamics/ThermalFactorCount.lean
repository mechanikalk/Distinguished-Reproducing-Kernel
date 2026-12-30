import ThermalFactorPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Exhaust all finite products by their own formation rule.
    The last alternative persists under every further multiplication. -/
theorem thermal_factor_cases (w : rw_marked Q e o f M D P)
    {allow : X → Prop} (two : IntrinsicSum Q e e r)
    (run : ShellProduct Q e o allow n A B) :
    (SameRow Q n o ∧ SameRow Q A e ∧ SameRow Q B e) ∨
    (SameRow Q n e ∧ ∃ x, allow x ∧ ShellFactor Q e o x A B) ∨
    (SameRow Q n r ∧ FactorPair Q e o r allow A B) ∨ FactorSurplus Q e o A B := by
  refine run (fun n A B =>
    (SameRow Q n o ∧ SameRow Q A e ∧ SameRow Q B e) ∨
    (SameRow Q n e ∧ ∃ x, allow x ∧ ShellFactor Q e o x A B) ∨
    (SameRow Q n r ∧ FactorPair Q e o r allow A B) ∨ FactorSurplus Q e o A B)
    (fun _ _ _ no ae be => .inl ⟨no,ae,be⟩) ?_
  intro i m a b c d x u v prev inc ax sx ua vb
  rcases prev with ⟨io,ae,be⟩ | ⟨ie,y,ay,sy⟩ | ⟨_,pair⟩ | more
  · obtain ⟨_,_,_,ru,rv⟩ := thermal_factor_expand w sx
    have uc := am_rev (am_congr w ua (am_one_right w ru) am_refl ae)
    have vd := am_rev (am_congr w vb (am_one_right w rv) am_refl be)
    have me := am_rev ((rc_add_zero w io).mp (an_swap w inc))
    exact .inr (.inl ⟨me,x,ax,sx.1,(ag_rows w am_refl am_refl uc).mp sx.2.1,
      (ag_rows w uc am_refl vd).mp sx.2.2⟩)
  · have mr := (an_group w).single ((ag_rows w ie am_refl am_refl).mp inc) two
    exact .inr (.inr (.inl ⟨mr,thermal_factor_pair w two ax ay sx sy ua vb⟩))
  · exact .inr (.inr (.inr (thermal_factor_third w two pair sx ua vb)))
  exact .inr (.inr (.inr (thermal_factor_stays w more sx ua vb)))

/-- A zero or single factor always has zero second difference. -/
theorem thermal_factor_short (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B)
    (pn : ro_positive Q e o N) (ed : IntrinsicSum Q e d A)
    (ad : IntrinsicSum Q A d B) : False := by
  obtain ⟨a,l,_,diff⟩ := thermal_factor_differences w two first second
  have zero : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
  have other : FactorDifferences Q e A B d o d :=
    ⟨ed,ad,o,zero,(rc_add_zero w am_refl).mpr am_refl⟩
  exact pn.2 (thermal_factor_identify w two diff other).2

/-- Exactly two factors survive the measured ratios. -/
theorem thermal_factor_count (w : rw_marked Q e o f M D P)
    {allow : X → Prop} (two : IntrinsicSum Q e e r)
    (hx : ∃ z, hs_pair Q e o true e z e z x)
    (hy : ∃ z, hs_pair Q e o true e z e z y)
    (xy : IntrinsicSum Q x y E) (pn : ro_positive Q e o N)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B)
    (run : ShellProduct Q e o allow n A B) :
    SameRow Q n r ∧ FactorPair Q e o r allow A B := by
  rcases thermal_factor_cases w two run with ⟨_,ae,be⟩ | ⟨_,_,_,step⟩ | pair | more
  · exact False.elim (thermal_factor_short w two first second pn
      ((rc_add_zero w am_refl).mpr (am_rev ae))
      ((rc_add_zero w am_refl).mpr (am_trans ae (am_rev be))))
  · exact False.elim (thermal_factor_short w two first second pn step.2.1 step.2.2)
  · exact pair
  exact False.elim (thermal_factor_exclude w two hx hy xy first second more)

#print axioms thermal_factor_cases
#print axioms thermal_factor_short
#print axioms thermal_factor_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
