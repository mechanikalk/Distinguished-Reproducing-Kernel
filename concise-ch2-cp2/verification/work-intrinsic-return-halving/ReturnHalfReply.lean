import ReturnHalfFinite
import ReturnHalfLogic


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

/-- Every finite batch can be answered by the same value in the two
    unit columns. This value is also a joint compact quadrance. -/
theorem hr_reply (h : rf_solution Q e K L) (law : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (bound : hr_bounded (Links K) e f)
    (d : dy_chain (Links K) e o D) (live : ∀ a b, D a b → NormLess (Links K) e a b)
    (U : X × X → Prop) (small : Batch U) (sub : ∀ a b, U (a,b) → D a b) :
    ∃ c u v x, K u e c ∧ L v e c ∧ ReadQ K o x c ∧ ReadQ L o x c ∧
      ∀ a b, U (a,b) → NormLess (Links K) e a c ∧ NormLess (Links K) e c b := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨a,b,ab,low⟩ := hr_smallest s d U small sub
  obtain ⟨oa,_,be⟩ := d.2.1 a b ab
  obtain ⟨c,ac,cb,⟨u,ku⟩,v,lv⟩ := hr_dense law s bound ((test _ _).mp oa)
    (live a b ab) ((test _ _).mp be)
  have oc := norm_strict_right p s.from_contact ((test _ _).mp oa) ac
  have ce := norm_strict_left p s.from_contact cb ((test _ _).mp be)
  have fc := norm_square_fixed p (lub_cone s (lub_le s oc))
  obtain ⟨x,q⟩ := (lub_radial s).mpr ⟨fc,lub_le s oc,ce⟩
  obtain ⟨k,_,l,_⟩ := gp_frame_native h
  obtain ⟨_,_,pk,pl⟩ := (rf_selection (rf_exist.mpr ⟨_,_,_,(rf_again h).1⟩)).mp (rf_again h).1
  exact ⟨c,u,v,x,(pk _ _ _).mpr ku,(pl _ _ _).mpr lv,(k _ _ _).mpr q,(l _ _ _).mpr q,
    fun i j ij => ⟨norm_strict_right p s.from_contact (low i j ij).1 ac,
      norm_strict_left p s.from_contact cb (low i j ij).2⟩⟩

theorem hr_local_of (h : rf_solution Q e K L) (law : rf_law (Links K) e o)
    (s : Start (Links K) e f o) (bound : hr_bounded (Links K) e f)
    (d : dy_chain (Links K) e o D) (live : ∀ a b, D a b → NormLess (Links K) e a b) :
    hr_local K L e D := by
  intro U small sub
  obtain ⟨c,u,v,_,k,l,_,_,r⟩ := hr_reply h law s bound d live U small sub
  exact ⟨c,u,v,k,l,r⟩

theorem hr_live (s : Start (Links K) e f o) (local' : hr_local K L e D) :
    ∀ a b, D a b → NormLess (Links K) e a b := by
  intro a b ab
  obtain ⟨_,_,_,_,_,interior⟩ := local' _ (Release.single (a,b)) (by
    intro x y eq
    cases eq
    exact ab)
  obtain ⟨l,r⟩ := interior a b rfl
  exact norm_strict_left s.1.spine s.from_contact l (lub_le s r)

#print axioms hr_reply
#print axioms hr_local_of
#print axioms hr_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
