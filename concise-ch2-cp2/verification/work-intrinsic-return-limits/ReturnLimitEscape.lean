import ReturnLimitTable
import ReturnLimitSize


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

/-- A new reading outside a countable schedule. It occurs in both
    unit columns. Both its name and its radial value evade the batches. -/
theorem lim_escape (h : rf_solution Q e K L) (c : lim_table K e)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ o x z u v, Origin (Links K) o ∧ ReadQ K o x z ∧ ReadQ L o x z ∧
      K u e z ∧ L v e z ∧ ∀ n, ¬ S n z ∧
        ∀ y, S n y → ¬ ReadQ K o y z ∧ ¬ ReadQ L o y z := by
  obtain ⟨Y,R,E,F,O,w⟩ := cx_source h
  obtain ⟨T,d,g,_,_,_,_,m,_⟩ := gp_frame_readings h w
  obtain ⟨o,a⟩ := d.right O
  have law := w.1
  have s := w.2.1
  have ax : DistinctAxis (Links K) e := (rf_again h).1.1
  let B := fun n z => (∃ x, S n x ∧ lim_size R E F T x z) ∨
    (∃ x y, S n x ∧ T x y ∧ Projective.quadrance R E true O y z)
  have batch : ∀ n, Batch (B n) := by
    intro n
    apply cl_union (lim_size_batch law s ax d g (fin n))
    apply lub_rad_image d m a (fin n)
    intro x
    obtain ⟨z,t,r,only⟩ := metric_value s.1.spine s.from_contact O x
    exact ⟨z,⟨t,r⟩,fun _ ⟨_,j⟩ => (only _ _ j).1⟩
  have fixed : ∀ n z, B n z → Adjoint R E F z z := by
    rintro _ _ (⟨_,_,_,_,_,_,sz,_⟩|⟨_,_,_,_,_,q⟩)
    · exact norm_square_fixed s.1.spine sz
    exact (lub_rad_bounds s q).1
  obtain ⟨A,i,read,step,_,skip⟩ := lim_avoid law s B batch fixed
  obtain ⟨t,up,least⟩ := (lim_frame h w).mp c A i read step
  obtain ⟨val,miss⟩ := skip t up least
  have st := lub_cone s ((lub_radial s).mp val).2.1
  obtain ⟨y,q⟩ := val
  obtain ⟨x,j⟩ := d.right y
  obtain ⟨z,k⟩ := d.right t
  have r := (m a j k).mpr q
  have same := (rf_again h).2.2.2.2.1
  have zero := (d.origin a).mpr s.1.spine.origin
  have cap : lub_cap (Links K) e o z := .inl ⟨x,((gp_frame_native h).1 _ _ _).mp r⟩
  obtain ⟨⟨u,ku⟩,v,lv⟩ := lim_labels h c zero cap
  refine ⟨o,x,z,u,v,zero,r,(same _ _ _).mpr r,ku,lv,?_⟩
  intro n
  refine ⟨fun nz => miss n (.inl ⟨z,nz,lim_size_self s k st⟩),?_⟩
  intro b nb
  obtain ⟨p,bp⟩ := d.left b
  have no : ¬ ReadQ K o b z := fun bz => miss n (.inr ⟨b,p,nb,bp,(m a bp k).mp bz⟩)
  exact ⟨no,fun l => no ((same _ _ _).mp l)⟩

#print axioms lim_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
