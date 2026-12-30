import BJRule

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


variable {A B C R S T : Prop}

/-- Each pair agrees on both readings exactly when both readings
    hold on the remaining point. -/
def BJCycle (A B C R S T : Prop) : Prop :=
  (((A ↔ B) ∧ (R ↔ S)) ↔ C ∧ T) ∧
  (((A ↔ C) ∧ (R ↔ T)) ↔ B ∧ S) ∧
  (((B ↔ C) ∧ (S ↔ T)) ↔ A ∧ R)

theorem bj_two (line : BJCycle A B C R S T)
    (dr : R ∨ ¬ R) (ds : S ∨ ¬ S) (a : A) (b : B) : C := by
  rcases dr with r|nr
  · exact ((line.2.2.mpr ⟨a,r⟩).1).mp b
  rcases ds with s|ns
  · exact ((line.2.1.mpr ⟨b,s⟩).1).mp a
  exact (line.1.mp ⟨⟨fun _ => b,fun _ => a⟩,
    ⟨fun r => (nr r).elim,fun s => (ns s).elim⟩⟩).1

/-- Two positive answers force the third. Three negative answers
    would force three distinct values of the other binary reading. -/
theorem bj_cycle (line : BJCycle A B C R S T)
    (da : A ∨ ¬ A) (dc : C ∨ ¬ C)
    (dr : R ∨ ¬ R) (ds : S ∨ ¬ S) (dt : T ∨ ¬ T) : C ↔ (A ↔ B) := by
  have xy := line.1
  have xz := line.2.1
  have yz := line.2.2
  constructor
  · intro c
    have ac : BJCycle A C B R T S := ⟨xz,xy,
      ⟨fun h => yz.mp ⟨h.1.symm,h.2.symm⟩,fun h =>
        ⟨(yz.mpr h).1.symm,(yz.mpr h).2.symm⟩⟩⟩
    have bc : BJCycle B C A S T R := ⟨yz,
      ⟨fun h => xy.mp ⟨h.1.symm,h.2.symm⟩,fun h =>
        ⟨(xy.mpr h).1.symm,(xy.mpr h).2.symm⟩⟩,
      ⟨fun h => xz.mp ⟨h.1.symm,h.2.symm⟩,fun h =>
        ⟨(xz.mpr h).1.symm,(xz.mpr h).2.symm⟩⟩⟩
    exact ⟨fun a => bj_two ac dr dt a c,fun b => bj_two bc ds dt b c⟩
  intro same
  rcases da with a|na
  · exact bj_two line dr ds a (same.mp a)
  rcases dc with c|nc
  · exact c
  have nb := fun b => na (same.mpr b)
  have ac : A ↔ C := ⟨fun a => (na a).elim,fun c => (nc c).elim⟩
  have bc : B ↔ C := same.symm.trans ac
  have rs := fun eq => nc (xy.mp ⟨same,eq⟩).1
  have rt := fun eq => nb (xz.mp ⟨ac,eq⟩).1
  have st := fun eq => na (yz.mp ⟨bc,eq⟩).1
  rcases dr with r|nr
  · have ns := fun s => rs ⟨fun _ => s,fun _ => r⟩
    have nt := fun t => rt ⟨fun _ => t,fun _ => r⟩
    exact (st ⟨fun s => (ns s).elim,fun t => (nt t).elim⟩).elim
  rcases ds with s|ns
  · rcases dt with t|nt
    · exact (st ⟨fun _ => t,fun _ => s⟩).elim
    exact (rt ⟨fun r => (nr r).elim,fun t => (nt t).elim⟩).elim
  exact (rs ⟨fun r => (nr r).elim,fun s => (ns s).elim⟩).elim

theorem bj_other (line : BJCycle A B C R S T) : BJCycle R S T A B C := by
  have swap : ∀ {a b c d : Prop}, (a ∧ b ↔ c ∧ d) → (b ∧ a ↔ d ∧ c) := by
    intro a b c d eq
    exact ⟨fun h => ⟨(eq.mp ⟨h.2,h.1⟩).2,(eq.mp ⟨h.2,h.1⟩).1⟩,
           fun h => ⟨(eq.mpr ⟨h.2,h.1⟩).2,(eq.mpr ⟨h.2,h.1⟩).1⟩⟩
  exact ⟨swap line.1,swap line.2.1,swap line.2.2⟩

#print axioms BJCycle
#print axioms bj_two
#print axioms bj_cycle
#print axioms bj_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
