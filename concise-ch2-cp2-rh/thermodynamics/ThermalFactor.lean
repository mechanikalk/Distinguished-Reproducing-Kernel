import ThermalResponse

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

/-- One measured form diagonal, read at one and two increments.
    No information about the final product or its length enters here. -/
def ShellFactor (Q : X → X → Prop) (e o x u v : X) : Prop :=
  (∃ y, hs_pair Q e o true e y e y x) ∧ IntrinsicSum Q e x u ∧ IntrinsicSum Q u x v

/-- The least relation containing the empty product and closed under
    multiplication by one more measured factor. A predicate tests which
    names can be used. The two readings always use the same factors. -/
def ShellProduct (Q : X → X → Prop) (e o : X) (allow : X → Prop) (n A B : X) : Prop :=
  ∀ R : X → X → X → Prop,
    (∀ n A B, SameRow Q n o → SameRow Q A e → SameRow Q B e → R n A B) →
    (∀ n m A B C D' x u v, R n A B → IntrinsicSum Q n e m → allow x →
      ShellFactor Q e o x u v → am_mul Q e o u A C → am_mul Q e o v B D' → R m C D') →
    R n A B

/-- First increment d, next increment l and half their difference N. -/
def FactorDifferences (Q : X → X → Prop) (e A B d N l : X) : Prop :=
  IntrinsicSum Q e d A ∧ IntrinsicSum Q A l B ∧
    ∃ t, IntrinsicSum Q N N t ∧ IntrinsicSum Q d t l

theorem thermal_factor_axis (w : rw_marked Q e o f M D P)
    (hx : ∃ y, hs_pair Q e o true e y e y x) :
    ro_positive Q e o x ∧ Aligned Q e x := by
  obtain ⟨p,ep,np⟩ := (shell_compact_range w).mp hx
  have px := ro_rise w np (ro_unit w) (an_swap w ep)
  exact ⟨px,am_star_axis w (ro_self w px.1)⟩

theorem thermal_factor_expand (w : rw_marked Q e o f M D P)
    (step : ShellFactor Q e o x u v) :
    ∃ t, IntrinsicSum Q x x t ∧ IntrinsicSum Q e t v ∧
      Aligned Q e u ∧ Aligned Q e v := by
  obtain ⟨hx,ex,ux⟩ := step
  have rx := (thermal_factor_axis w hx).2
  have ru := an_sum_axis w am_unit rx ex
  obtain ⟨t,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  exact ⟨t,xx,az_rotate w ex xx ux,ru,an_sum_axis w ru rx ux⟩

/-- Two simultaneous fits fix the successive increments. -/
theorem thermal_factor_differences (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (first : ShiftFit Q e o e E N A) (second : ShiftFit Q e o r E N B) :
    ∃ d l, IntrinsicSum Q E N d ∧ FactorDifferences Q e A B d N l := by
  obtain ⟨p,d,t,ep,ed,dt,et⟩ := first
  have en := (ag_rows w am_refl (am_congr w ep am_one_left am_refl am_refl) am_refl).mp ed
  have ea := (ag_rows w am_refl (am_congr w dt am_one_left am_refl am_refl) am_refl).mp et
  obtain ⟨j,b,c,rj,ej,rc,ec⟩ := second
  have nn := (ri_double w two).mp rj
  have bb := (ri_double w two).mp rc
  have dn := thermal_regroup w en nn ej
  obtain ⟨l,dj⟩ := (an_group w).reversible.toProbeSum.total d j
  have bn := thermal_regroup w dn nn dj
  have dl := az_rotate w dn (an_swap w bn) bb
  exact ⟨d,l,en,ea,thermal_regroup w ea dl ec,j,nn,dj⟩

theorem thermal_factor_identify (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (one : FactorDifferences Q e A B d N l)
    (other : FactorDifferences Q e A B a b c) :
    SameRow Q d a ∧ SameRow Q N b := by
  obtain ⟨ed,al,t,nn,dt⟩ := one
  obtain ⟨ea,ac,u,bb,au⟩ := other
  have g := an_group w
  have da := g.cancel ed ea am_refl
  have tu := g.cancel ((ag_rows w da am_refl am_refl).mp dt) au (g.cancel al ac am_refl)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  exact ⟨da,(am_cancel w pr.2 (thermal_twice w two nn) (thermal_twice w two bb)).mpr tu⟩

#print axioms ShellFactor
#print axioms ShellProduct
#print axioms FactorDifferences
#print axioms thermal_factor_axis
#print axioms thermal_factor_expand
#print axioms thermal_factor_differences
#print axioms thermal_factor_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
