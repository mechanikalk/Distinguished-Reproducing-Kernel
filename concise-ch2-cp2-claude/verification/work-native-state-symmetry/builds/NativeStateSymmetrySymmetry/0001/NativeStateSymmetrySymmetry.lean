import NativeStateSymmetryRelation
import NativeStateSymmetryMetrics
import NativeStateSymmetryOrbit

/-! A correspondence preserving the entire labelled table is the same as one preserving its least incidence subtable. Both are equivalent to preserving incidence and the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem replace_edges (d : Bridge Q P D) (a : Equivalent Q U) (b : Equivalent P V) :
    Bridge U V D :=
  ⟨d.left,d.right,fun {x y u v} l r => (a x y).symm.trans ((d.edge l r).trans (b u v))⟩

theorem replace_graphs (d : Corresponds D K L) (a : Agree K A) (b : Agree L B) :
    Corresponds D A B :=
  ⟨d.1,fun {x y z u v w} l r t => (a x y z).symm.trans ((d.2 l r t).trans (b u v w))⟩

theorem residue_row (k : Datum K e f o) (x z : X) : ConstantRow (Residue K) x z ↔ x=o ∧ z=e :=
  (residue_rows K x z).symm.trans (contains_row k (L:=K) (fun _ _ _ => id)
    (fun _ _ => Iff.rfl) x z)

variable (k₁ : RealizesTable Q e f o K) (k₂ : RealizesTable P g i j L)
include k₁ k₂

theorem residue_mark (c : Corresponds D (Residue K) (Residue L)) :
    Bridge Q P D ∧ D e g := by
  have d := replace_edges c.edges (residue_edges K).reverse (residue_edges L).reverse
  obtain ⟨u,l⟩ := c.1.1 o
  obtain ⟨v,r⟩ := c.1.1 e
  have a := (residue_row k₂.1 u v).mp ((c.rows l r).mp ((residue_row k₁.1 o e).mpr ⟨rfl,rfl⟩))
  exact ⟨replace_edges d k₁.2.reverse k₂.2.reverse,a.2 ▸ r⟩

theorem carry_full (d : Bridge Q P D) (m : D e g) : Corresponds D K L :=
  ⟨⟨d.left,d.right⟩,fun {x y z u v w} dx dy dz => (k₁.dual x y z).trans
    ((carry_dual k₁.spine k₂.spine d m true dx dy dz).trans (k₂.dual u v w).symm)⟩

theorem state_iff : Corresponds D K L ↔ Bridge Q P D ∧ D e g :=
  ⟨fun c => residue_mark k₁ k₂ c.residue,fun ⟨d,m⟩ => carry_full k₁ k₂ d m⟩

theorem residue_iff : Corresponds D (Residue K) (Residue L) ↔ Corresponds D K L :=
  ⟨fun c => (state_iff k₁ k₂).mpr (residue_mark k₁ k₂ c),Corresponds.residue⟩

#print axioms replace_edges
#print axioms replace_graphs
#print axioms residue_row
#print axioms residue_mark
#print axioms carry_full
#print axioms state_iff
#print axioms residue_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
