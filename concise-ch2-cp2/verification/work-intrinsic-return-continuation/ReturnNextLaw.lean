import ReturnNextOutputs


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Every relationship between two outputs can be reproduced by
    reading one pair in both orders. Both tables are tested. The
    choice of table for the new pair and the reported orders are free. -/
def nx_return (K L : X → X → X → Prop) :=
  ∀ x y, (∃ a b, K a b x ∨ L a b x) → (∃ c d, K c d y ∨ L c d y) →
    ∃ u v, (∃ a b, (K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v)) ∧
      nx_echo K x y u v ∧ nx_echo L x y u v

variable {L : X → X → X → Prop}

theorem nx_exchange : nx_return K L ↔ nx_return L K := by
  have swap {A B : X → X → X → Prop} (g : nx_return A B) : nx_return B A := by
    rintro x y ⟨a,b,ab⟩ ⟨c,d,cd⟩
    obtain ⟨u,v,⟨i,j,pair⟩,m,n⟩ := g x y ⟨a,b,ab.symm⟩ ⟨c,d,cd.symm⟩
    exact ⟨u,v,⟨i,j,pair.symm⟩,n,m⟩
  exact ⟨swap,swap⟩

theorem nx_as_compact (du : Partners K L e f o)
    (cell : ∃ a b, K a b x ∨ L a b x) : ∃ a b, K a b x := by
  obtain ⟨a,b,h⟩ := cell
  rcases h with k|l
  · exact ⟨a,b,k⟩
  obtain ⟨z,ze⟩ := nx_positive du l
  exact ⟨z,e,ze⟩

/-- Resolve the order and table and recover the entire probe family
    from the two labels, without assuming the full growth rule. -/
theorem nx_restore (du : Partners K L e f o)
    (edge : ∃ a b, (K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v))
    (pos : nx_echo K x y u v) (neg : nx_echo L x y u v) :
    ∃ i j s t, K i j s ∧ K j i t ∧ SameProbes (Links K) x y s t := by
  have rev : ∃ a b, K a b u ∧ K b a v := by
    rcases edge with ⟨a,b,h|h⟩
    · exact ⟨a,b,h⟩
    exact (nx_outputs du).mpr ⟨a,b,h⟩
  obtain ⟨a,b,k,l⟩ := rev
  rcases nx_joint du pos neg with fwd|back
  · exact ⟨a,b,u,v,k,l,fwd⟩
  exact ⟨b,a,v,u,l,k,back⟩

theorem nx_full (du : Partners K L e f o) : nx_return K L ↔ cl_full K := by
  have r := datum_returns_at du.1
  constructor
  · rintro law M d ⟨a,b,c,j,x,y,ax,cy,hit⟩
    obtain ⟨_,_,edge,pos,neg⟩ := law x y ⟨a,b,.inl ax⟩ ⟨c,j,.inl cy⟩
    obtain ⟨i,k,u,v,ik,ki,same⟩ := nx_restore du edge pos neg
    exact ⟨i,k,u,v,ik,ki,(same M d).mp hit⟩
  intro full x y left right
  obtain ⟨_,_,ax⟩ := nx_as_compact du left
  obtain ⟨_,_,by'⟩ := nx_as_compact du right
  obtain ⟨a,u,v,ae,ea,same⟩ := cl_all r (cl_history r full) ax by'
  exact ⟨u,v,⟨a,e,.inl ⟨ae,ea⟩⟩,(nx_echo_iff du).mpr (.inl same)⟩

#print axioms nx_return
#print axioms nx_exchange
#print axioms nx_as_compact
#print axioms nx_restore
#print axioms nx_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
