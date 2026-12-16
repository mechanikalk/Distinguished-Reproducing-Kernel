import ReflectTower

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- The projection is an inverse on actual points and on all labels.
   Recording incidence independently also lets us test unmarked bridges. -/
def Iso (s t : Stage) (i : s.1 → t.1) (j : t.1 → s.1) :=
  (∀ x, j (i x)=x) ∧ (∀ y, i (j y)=y) ∧
  j t.2.val.2.1=s.2.val.2.1 ∧ j t.2.val.2.2.1=s.2.val.2.2.1 ∧
  j t.2.val.2.2.2=s.2.val.2.2.2 ∧
  (∀ x y, t.2.val.1 (i x) (i y)=i (s.2.val.1 x y)) ∧
  ∀ u v, Links (Entries t.2.val.1) u v ↔ Links (Entries s.2.val.1) (j u) (j v)

theorem step_iso (s : Stage) (st : StableEquality s.1)
    (twin : TwinRepresentative (Links (Entries s.2.val.1)) s.2.val.2.1 s.2.val.2.2.1) :
    ∃ i j, Iso s (advance s) i j := by
  let F := s.2.val.1
  let r := (local_iff F).mp s.2.property
  let p := r.source.diagonal.tests.1.geometry.spine
  obtain ⟨σ,sec,op,_⟩ := section_of_twin F r twin
  exact ⟨σ,Flag.point,sec,(stable_iff_section p σ sec).mp st,rfl,rfl,rfl,op,
    fun u v => (lift_edges F r u v).symm⟩

theorem next_representative (s : Stage) :
    let t := advance s
    TwinRepresentative (Links (Entries t.2.val.1)) t.2.val.2.1 t.2.val.2.2.1 := by
  let F := s.2.val.1
  let r := (local_iff F).mp s.2.property
  let p := r.source.diagonal.tests.1.geometry.spine
  exact ⟨Flag.turn p,fun h => congrArg (Flag.turn p) h,
    fun u => ⟨u.turn p,rfl⟩,rfl,next_twin F r⟩

theorem all_iso (s : Stage) (st : StableEquality s.1)
    (twin : TwinRepresentative (Links (Entries s.2.val.1)) s.2.val.2.1 s.2.val.2.2.1)
    (n : Nat) :
    let t := tower s n
    Rigid t.2.val.1 ∧ ∃ i j, Iso s t i j := by
  refine ⟨stable_rigid _ ((local_iff _).mp (tower s n).2.property)
    ((at_stage s n).2.2.2.mpr st),?_⟩
  induction n with
  | zero => exact ⟨id,id,fun _ => rfl,fun _ => rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  | succ n ih =>
    let t := tower s n
    have pair : TwinRepresentative (Links (Entries t.2.val.1)) t.2.val.2.1 t.2.val.2.2.1 := by
      unfold t
      cases n with
      | zero => exact twin
      | succ k => exact next_representative (tower s k)
    obtain ⟨i,j,l,r,e₀,f₀,o₀,a,b⟩ := ih
    obtain ⟨u,v,l',r',e₁,f₁,o₁,a',b'⟩ := step_iso t ((at_stage s n).2.2.2.mpr st) pair
    exact ⟨fun x => u (i x),fun y => j (v y),
      fun x => (congrArg j (l' (i x))).trans (l x),
      fun y => (congrArg u (r (v y))).trans (r' y),
      (congrArg j e₁).trans e₀,(congrArg j f₁).trans f₀,(congrArg j o₁).trans o₀,
      fun x y => (a' (i x) (i y)).trans (congrArg u (a x y)),
      fun x y => (b' x y).trans (b (v x) (v y))⟩

#print axioms Iso
#print axioms step_iso
#print axioms next_representative
#print axioms all_iso
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
