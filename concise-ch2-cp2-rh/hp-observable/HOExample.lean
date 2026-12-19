import HOBoundary

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Retain a genuine zero from the previous two-place example. -/
theorem ho_zero (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop) (φ ρ : α → X) (j : X),
      IndexSum Q o I F ∧ HPMode Q e o K L o I F R φ ρ ∧
      HTEigen Q e o F R o ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) ∧
      HOAction Q e o F R ((e,φ),(j,ρ)) ((o,φ),(e,ρ)) := by
  obtain ⟨α,I,F,R,φ,ρ,_,_,_,_,_,j,_,_,_,idx,_,_,_,mode,_,_,_,_,ev,_⟩ := ht_example w k' l' hi
  exact ⟨α,I,F,R,φ,ρ,j,idx,mode,ev,ho_retain w idx mode.1 ev⟩

/-- A common live witness for all three tests, for each p, turn and frame. -/
theorem ho_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (hi : Turn Q e o i) (fr : PlaneFrame Q e o e e b) :
    ∃ h d U V, am_mul Q e o i h d ∧ ¬ SameRow Q h o ∧
      HOEigen Q e o K L p h U V ∧ GraphNull Q e o K L d HOPlaces (HOSum Q o) (HOEdge Q e o K L p) ∧
      HODiagonal Q e o K L p d b := by
  obtain ⟨⟨h,_,hh⟩,live⟩ := ho_positive w pr pn en
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  have ev := (ho_live w k' l' pr pn en).mpr hh
  have comp := ho_compare w k' l' pr pn en fr hi ih (ad_axis w hh)
  have diag := comp.2.mpr ev
  obtain ⟨U,V,pair⟩ := ev
  exact ⟨h,d,U,V,ih,fun eq => live ((am_zero w hh).mpr (.inl eq)),pair,comp.1.mp diag,diag⟩

#print axioms ho_zero
#print axioms ho_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
