import ReturnInducedTransport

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

/-- Literal restriction. No new point identification or quotient is used. -/
def idc_rel (R : Y → Y → Prop) (V : Y → Prop) (x y : Subtype V) := R x.val y.val

def idc_table (C : Y → Y → Y → Prop) (V : Y → Prop) (x y z : Subtype V) :=
  C x.val y.val z.val

def idc_trace (T : X → Y → Prop) (V : Y → Prop) (x : X) (y : Subtype V) := T x y.val

theorem idc_graph (left : ∀ x, ∃ y, T x y)
    (edge : ∀ {x y a b}, T x a → T y b → (Q x y ↔ R a b))
    (image : ∀ y, V y ↔ ∃ x, T x y) :
    Bridge Q (idc_rel R V) (idc_trace T V) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := left x
    exact ⟨⟨y,(image y).mpr ⟨x,xy⟩⟩,xy⟩
  · intro y
    exact (image _).mp y.property
  exact fun i j => edge i j

theorem idc_cut (h : rf_solution Q e K L) (left : ∀ x, ∃ y, T x y) (ee : T e E)
    (edge : ∀ {x y a b}, T x a → T y b → (Q x y ↔ R a b))
    (single : ∀ {x i j}, Radial Q e x → T x i → T x j → i=j)
    (k : ir_carry T K C) (l : ir_carry T L D')
    (image : ∀ y, V y ↔ ∃ x, T x y) (unit : V E) :
    rf_solution (idc_rel R V) ⟨E,unit⟩ (idc_table C V) (idc_table D' V) := by
  have d := idc_graph left edge image
  have m : idc_trace T V e ⟨E,unit⟩ := ee
  refine idc_transport h d m (idc_axis d h.1 m ?_) (fun i j t => k i j t)
    (fun i j t => l i j t)
  rintro x ⟨u,hu⟩ ⟨v,hv⟩ rx a b
  have w : u=v := single rx a b
  subst v
  rfl

theorem idc_grid (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (image : ∀ y, V y ↔ ∃ x, gp_grid Q e f R E F T x y)
    (unit : V E) :
    rf_solution (idc_rel R V) ⟨E,unit⟩ (idc_table (Dual R E true) V)
      (idc_table (Dual R E false) V) := by
  have du (sign : Bool) : ir_carry (gp_grid Q e f R E F T)
      (Dual Q e sign) (Dual R E sign) :=
    gp_table s t m sign (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  exact idc_cut (tn_direct h) (gp_grid_total s t m) (gp_grid_axis s t m (gp_one m))
    (gp_grid_edge s t m) (fun r u v =>
      gp_single m (gp_grid_left s t m u r) (gp_grid_left s t m v r))
    (du true) (du false) image unit

#print axioms idc_rel
#print axioms idc_table
#print axioms idc_trace
#print axioms idc_graph
#print axioms idc_cut
#print axioms idc_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
