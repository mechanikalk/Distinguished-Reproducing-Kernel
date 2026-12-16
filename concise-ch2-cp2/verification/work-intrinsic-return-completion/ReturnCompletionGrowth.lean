import ReturnCompletionGap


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

/-- Any prescribed finite batch can be included in one legal successor.
    This is a statement of permission. No schedule is supplied. -/
theorem lub_extend (r : ReturnsAt K e f o) (h : rf_law (Links K) e o)
    (small : Batch U) (live : ∃ x, U x) {V : X → Prop} (request : Batch V) :
    ∃ W, cl_larger K U W ∧ nx_stage K (Dual (Links K) e false) U W ∧
      ro_keep (Links K) U W ∧ ∀ x, V x → W x := by
  have full := (ev_rebuilt r).2.2.mp (rf_law_iff.mp h)
  have du := nx_partner r
  obtain ⟨T,g,a,b⟩ := nx_extend du ((nx_full du).mpr full) small live
  refine ⟨_,nx_larger g request,⟨fun x u => .inl (a x u),?_⟩,
    ro_any (ro_invariant r full) _ _,fun _ v => .inr v⟩
  intro x y ax ay
  obtain ⟨i,j,u,v,pi,pj,pu,pv,k,l,m⟩ := b x y ax ay
  exact ⟨i,j,u,v,.inl pi,.inl pj,.inl pu,.inl pv,k,l,m⟩

/-- Any countable schedule of finite batches can be exceeded at one
    legal step from any finite live starting state. The schedule here
    may be infinite in time, with a finite batch at each index. -/
theorem lub_fresh (r : ReturnsAt K e f o) (h : rf_law (Links K) e o)
    (c : lub_table K e) (small : Batch U) (live : ∃ x, U x)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    ∃ W x z, cl_larger K U W ∧ nx_stage K (Dual (Links K) e false) U W ∧
      ro_keep (Links K) U W ∧ W o ∧ W x ∧ W z ∧ ReadQ K o x z ∧
      ∀ n y, S n y → ¬ ReadQ K o y z := by
  have a := tn_direct h
  have q := rf_exist.mpr ⟨_,_,_,a⟩
  obtain ⟨axis,unit,_⟩ := (rf_selection q).mp a
  have b : rf_solution (Links K) e K (Dual (Links K) e false) :=
    (rf_selection q).mpr ⟨axis,unit,(geometry r).2.2.2,fun _ _ _ => Iff.rfl⟩
  obtain ⟨p,x,z,zero,read,_,miss⟩ := lub_escape b c S fin
  have eq := r.spine.pin zero
  subst p
  obtain ⟨W,l,n,k,u⟩ := lub_extend r h small live
    (Release.insert o (Release.insert x (Release.single z)))
  exact ⟨W,x,z,l,n,k,u _ (.inr rfl),u _ (.inl (.inr rfl)),u _ (.inl (.inl rfl)),read,
    fun i y d => (miss i y d).1⟩

#print axioms lub_extend
#print axioms lub_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
