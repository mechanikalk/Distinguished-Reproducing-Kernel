import NativeIntrinsicBitsEntry

/-! Restrict the possible points by one incidence observation. Keep every strict restriction at once so that an early empty row cannot end the process. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {U V : X → Prop} {F G : (X → Prop) → Prop}

def Narrow (Q : X → X → Prop) (F : (X → Prop) → Prop) (V : X → Prop) :=
  ∃ U, F U ∧ ∃ a b, U b ∧ ¬ Q a b ∧ ∀ x, V x ↔ U x ∧ Q a x

def RowStages (Q M : X → X → Prop) (e : X) (F : (X → Prop) → Prop) (t : X) :=
  ∀ R : ((X → Prop) → Prop) → X → Prop, R (fun U => ∀ x, U x) e →
    (∀ G a b, R G a → (∃ V, Narrow Q G V) → M a b → R (Narrow Q G) b) → R F t

theorem narrow_cut (fu : F U) (u : U b) (m : ¬ Q a b) : Narrow Q F (fun x => U x ∧ Q a x) :=
  ⟨U,fu,a,b,u,m,fun _ => Iff.rfl⟩

theorem RowStages.seed (Q M : X → X → Prop) (e : X) : RowStages Q M e (fun U => ∀ x, U x) e :=
  fun _ init _ => init

theorem RowStages.more (h : RowStages Q M e F x) (c : ∃ V, Narrow Q F V) (a : M x y) :
    RowStages Q M e (Narrow Q F) y :=
  fun R init step => step F x y (h R init step) c a

#print axioms Narrow
#print axioms RowStages
#print axioms narrow_cut
#print axioms RowStages.seed
#print axioms RowStages.more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
