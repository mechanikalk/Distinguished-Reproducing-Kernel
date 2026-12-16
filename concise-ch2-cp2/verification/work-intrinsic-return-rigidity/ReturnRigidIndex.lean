import ReturnRigidTrace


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

theorem rr_stage_le {n m : Nat} (le : n ≤ m) (s : Growth.Stage K n x) :
    Growth.Stage K m x := by
  induction le with
  | refl => exact s
  | step _ ih => exact .inl ih

theorem rr_injective (k : ir_table K) (z : Origin (Links K) o) {m n : Nat}
    (hx : rr_trace K o m x) (hy : rr_trace K o n x) : m=n := by
  rcases Nat.lt_trichotomy m n with lt|eq|gt
  · cases n with
    | zero => exact (Nat.not_lt_zero m lt).elim
    | succ n =>
      have s := rr_stage_le (Nat.le_of_succ_le_succ lt) (rr_max k z m hx).1
      exact (rr_outside k z n hy ⟨x,s,(rg_radial k).1 x⟩).elim
  · exact eq
  cases m with
  | zero => exact (Nat.not_lt_zero n gt).elim
  | succ m =>
    have s := rr_stage_le (Nat.le_of_succ_le_succ gt) (rr_max k z n hy).1
    exact (rr_outside k z m hx ⟨x,s,(rg_radial k).1 x⟩).elim

theorem rr_support (g : ir_base Q e o) (c : sc_cycle Q e o) :
    Origin (Links (Dual Q e true)) o :=
  fun x hit => g.2.1 x (((ir_read g c).1 o x).mpr hit)

/-- A probe through any positive iterate detects its exact position.
    Different names for the same off-axis row do not affect the result. -/
theorem rr_index (h : rb_constraints Q e o) (neq : e≠o) {m n : Nat}
    (hx : rr_trace (Dual Q e true) o m x)
    (hy : rr_trace (Dual Q e true) o n y) (yt : Q y t) :
    Q x t ↔ m=n := by
  obtain ⟨g,c⟩ := rr_previous h neq
  have k := (dc_outcome g c).1
  have z := rr_support g c
  constructor
  · intro xt
    have eq := rr_contact h neq (rr_stage_axis g c m (rr_max k z m hx).1)
      (rr_stage_axis g c n (rr_max k z n hy).1) xt yt
    subst y
    exact rr_injective k z hx hy
  intro eq
  subst n
  obtain ⟨_,_,only⟩ := rr_value g c m
  exact ((only x hx).trans (only y hy).symm).symm ▸ yt

theorem rr_probe (h : rb_constraints Q e o) (neq : e≠o) (n : Nat)
    (hx : rr_trace (Dual Q e true) o (n+1) x) :
    ∃ t, Q x t ∧ ∀ a, Growth.Stage (Dual Q e true) n a → ¬ Q a t := by
  obtain ⟨g,c⟩ := rr_previous h neq
  obtain ⟨k,l,_⟩ := dc_outcome g c
  have z := rr_support g c
  have out := rr_outside k z n hx
  obtain ⟨refl,_,_,least,nbr⟩ := rg_radial k
  have so : Growth.Stage (Dual Q e true) n o :=
    rr_stage_le (Nat.zero_le n) (show Growth.Stage (Dual Q e true) 0 o from z)
  obtain ⟨t,edge⟩ := nbr x (fun orig => out ⟨o,so,(least x).mp orig o⟩)
  have xt := (l _ _).mpr edge
  refine ⟨t,xt,?_⟩
  intro a sa at'
  have eq := rr_contact h neq (rr_stage_axis g c n sa)
    (rr_stage_axis g c (n+1) (rr_max k z _ hx).1) at' xt
  exact out ⟨x,eq ▸ sa,refl x⟩

#print axioms rr_stage_le
#print axioms rr_injective
#print axioms rr_support
#print axioms rr_index
#print axioms rr_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
