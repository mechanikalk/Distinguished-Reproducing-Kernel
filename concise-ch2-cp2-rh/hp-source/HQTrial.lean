import HNReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h i j q x y z : X}
variable {K L : X → X → X → Prop}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {T : X → X → (X → X → X → Prop) → Prop}

/-- A scalar trial on the graph. The two boundary readings must
    account for every test on this graph, including tests off the axis. -/
def HQTrial (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (d : X)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop)
    (A : X → X → (α → X) → (α → X) → Prop) (x h y j : X) : Prop :=
  Aligned Q e x ∧ Aligned Q e h ∧ Aligned Q e y ∧ Aligned Q e j ∧
    ∃ φ ρ, A x y φ ρ ∧ HKAxis Q e I φ ∧
      BoundaryRead Q e o
        (fun ξ η t => ∃ ψ σ, A ξ η ψ σ ∧ HKSum Q e o K L d F φ ρ ψ σ t) h j

/-- Exact representation of the test readings transfers the same
    boundary coefficients in both directions. -/
theorem hq_trial (fit : HKFit Q e o K L d I F A T) :
    HQTrial Q e o K L d I F A x h y j ↔
      Aligned Q e x ∧ Aligned Q e h ∧ Aligned Q e y ∧ Aligned Q e j ∧
        ∃ B, T x y B ∧ BoundaryRead Q e o B h j := by
  constructor
  · rintro ⟨rx,rh,ry,rj,φ,ρ,mem,axis,read⟩
    obtain ⟨B,trial,rep⟩ := fit.1 x y φ ρ mem axis
    exact ⟨rx,rh,ry,rj,B,trial,fun ξ η t val => read ξ η t ((rep ξ η t).mp val)⟩
  rintro ⟨rx,rh,ry,rj,B,trial,read⟩
  obtain ⟨φ,ρ,mem,axis,rep⟩ := fit.2 x y B rx trial
  exact ⟨rx,rh,ry,rj,φ,ρ,mem,axis,fun ξ η t val => read ξ η t ((rep ξ η t).mpr val)⟩

/-- For every aligned input pair the string supplies a trial on
    the given graph, with both outgoing readings realized together. -/
theorem hq_realize (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T)
    (fit : HKFit Q e o K L d I F A T) (rx : Aligned Q e x) (rh : Aligned Q e h) :
    ∃ y j, HQTrial Q e o K L d I F A x h y j := by
  obtain ⟨y,j,B,ry,rj,trial,read⟩ := string_realize w hi k' l' dd path rx rh
  exact ⟨y,j,(hq_trial fit).mpr ⟨rx,rh,ry,rj,B,trial,read⟩⟩

#print axioms HQTrial
#print axioms hq_trial
#print axioms hq_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
