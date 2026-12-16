import ReturnCompletionRadial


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Finite insertion is preserved by a total single-valued relation.
    The proof handles one inserted point at a time. -/
theorem lub_rad_send (L : X → Y → Prop) (u : Batch U)
    (one : ∀ x, ∃ z, L x z ∧ ∀ w, L x w → w=z) :
    Batch (fun z => ∃ x, U x ∧ L x z) := by
  obtain ⟨S,fin,eq⟩ := u
  have img : Batch (fun z => ∃ x, S x ∧ L x z) := by
    refine fin (fun A => Batch (fun z => ∃ x, A x ∧ L x z)) ?_ ?_
    · exact ⟨fun _ => False,fun _ init _ => init,fun _ =>
        ⟨fun ⟨_,bad,_⟩ => bad,False.elim⟩⟩
    intro A a ih
    obtain ⟨b,ab,only⟩ := one a
    apply Release.reindex (Release.insert b ih)
    intro z
    constructor
    · rintro ⟨x,h|rfl,xz⟩
      · exact .inl ⟨x,h,xz⟩
      exact .inr (only z xz)
    rintro (⟨x,h,xz⟩|rfl)
    · exact ⟨x,.inl h,xz⟩
    exact ⟨a,.inr rfl,ab⟩
  exact Release.reindex img (fun _ => exists_congr fun x => and_congr (eq x) Iff.rfl)

theorem lub_rad_batch (s : Start Q e f o) (u : Batch U) :
    Batch (fun z => ∃ x, U x ∧ Projective.quadrance Q e true o x z) := by
  apply lub_rad_send (Projective.quadrance Q e true o) u
  intro x
  obtain ⟨z,t,h,only⟩ := metric_value s.1.spine s.from_contact o x
  exact ⟨z,⟨t,h⟩,fun w ⟨_,k⟩ => (only w _ k).1⟩

/-- Repeated target names give the same result. Pull the reading back
    once, then carry it forward along each other name of the source. -/
theorem lub_rad_image (d : Bridge Q R T) (m : ir_carry T K C) (a : T o O)
    (u : Batch U) (one : ∀ x, ∃ z, C O x z ∧ ∀ w, C O x w → w=z) :
    Batch (fun z => ∃ x y, U x ∧ T x y ∧ C O y z) := by
  have h : Batch (fun z => ∃ x, U x ∧ ∃ y, T x y ∧ C O y z) := by
    apply lub_rad_send (fun x z => ∃ y, T x y ∧ C O y z) u
    intro x
    obtain ⟨y,xy⟩ := d.left x
    obtain ⟨z,yz,only⟩ := one y
    refine ⟨z,⟨y,xy,yz⟩,?_⟩
    rintro w ⟨v,xv,vw⟩
    obtain ⟨l,lw⟩ := d.right w
    exact only w ((m a xy lw).mp ((m a xv lw).mpr vw))
  apply Release.reindex h
  intro z
  exact ⟨fun ⟨x,y,hx,xy,yz⟩ => ⟨x,hx,y,xy,yz⟩,
    fun ⟨x,hx,y,xy,yz⟩ => ⟨x,y,hx,xy,yz⟩⟩

#print axioms lub_rad_send
#print axioms lub_rad_batch
#print axioms lub_rad_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
