import ReturnOrbitSignRow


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
variable {x' y' z' w' u' v' : X}

/-- A single orientation for every ordered pair of the state.
    The second branch reverses both readings together. -/
def ro_sign_exact (Q D : X → X → Prop) (s : Bool) : Prop :=
  ∀ {x y u v}, D x u → D y v →
    if s then SameProbes Q x y u v else SameProbes Q x y v u

/-- An asymmetric cell follows from the operator identities alone. -/
theorem ro_sign_witness (r : ReturnsAt K e f o) (prod : ∃ d, ordered_products r.spine d) :
    ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t := by
  obtain ⟨I,ph⟩ := (ordered_phase_iff r).mp ((ordered_full r).mpr prod)
  obtain ⟨s,_,si,_⟩ := I.property
  obtain ⟨t,_,nt,_⟩ := (polar_code_neg r.spine I).property
  obtain ⟨⟨a,b,ab,ba⟩,_⟩ := (ordered_phase_read r si nt).mp ph
  exact ⟨a,b,s,t,ab,ba,fun eq => (ordered_phase_orientations r ph).1
    ((polar_code_iff si nt).mpr eq)⟩

/-- Both choices at an asymmetric cell would identify its two labels. -/
theorem ro_sign_exclusive (r : ReturnsAt K e f o)
    (ab : K a b x) (ba : K b a y) (ne : x ≠ y)
    (g : SameProbes (Links K) a b i j) (k : SameProbes (Links K) a b j i) : False :=
  ne (datum_functional r.datum _ _ _ _ ((cl_copy r g x).1.mp ab) ((cl_copy r k y).2.mp ba))

/-- Orientation at one asymmetric cell determines the entire motion. -/
theorem ro_sign_test (du : Partners K L e f o) (m : ro_sign_motion K L D)
    (ab : K a b x) (ba : K b a y) (ne : x ≠ y) (di : D a i) (dj : D b j) :
    (ro_sign_exact (Links K) D true ↔ SameProbes (Links K) a b i j) ∧
    (ro_sign_exact (Links K) D false ↔ SameProbes (Links K) a b j i) := by
  have con := ro_sign_exclusive (datum_returns_at du.1) ab ba ne (i:=i) (j:=j)
  refine ⟨⟨fun p => p di dj,?_⟩,⟨fun p => p di dj,?_⟩⟩
  · intro g x y u v dx dy
    exact ((ro_sign_rectangle du m di dx dj dy).resolve_right (fun k => con g k.1)).2
  intro g x y u v dx dy
  exact ((ro_sign_rectangle du m di dx dj dy).resolve_left (fun k => con k.1 g)).2

/-- One asymmetric cell suffices for a unique global orientation. -/
theorem ro_sign_global (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (m : ro_sign_motion K L D) :
    (ro_sign_exact (Links K) D true ∨ ro_sign_exact (Links K) D false) ∧
    ¬(ro_sign_exact (Links K) D true ∧ ro_sign_exact (Links K) D false) := by
  obtain ⟨a,b,_,_,ab,ba,ne⟩ := h
  obtain ⟨i,di⟩ := m.1 a
  obtain ⟨j,dj⟩ := m.1 b
  have t := ro_sign_test du m ab ba ne di dj
  exact ⟨(ro_sign_cell du m di dj).imp t.1.mpr t.2.mpr,fun k =>
    ro_sign_exclusive (datum_returns_at du.1) ab ba ne (t.1.mp k.1) (t.2.mp k.2)⟩

/-- Carry a fixed orientation from probes back to both original tables. -/
theorem ro_sign_labels (du : Partners K L e f o) (g : SameProbes (Links K) x y u v)
    (z : X) : (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  have r := datum_returns_at du.1
  exact ⟨(cl_copy r g z).1,dual_probes r.spine false (sd_pair_dual du) x y u v g z⟩

/-- Independent per-cell echoes are equivalent to a single orientation
    of all labels on both tables for left-total correspondences. -/
theorem ro_sign_tables (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (full : ∀ x, ∃ u, D x u) :
    ro_sign_motion K L D ↔
    (∀ {x y u v}, D x u → D y v → ∀ z, (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z)) ∨
    (∀ {x y u v}, D x u → D y v → ∀ z, (K x y z ↔ K v u z) ∧ (L x y z ↔ L v u z)) := by
  constructor
  · intro m
    rcases (ro_sign_global du h m).1 with g|g
    · left
      intro x y u v dx dy
      exact ro_sign_labels du (g dx dy)
    right
    intro x y u v dx dy
    exact ro_sign_labels du (g dx dy)
  intro t
  refine ⟨full,?_⟩
  intro x y u v dx dy
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨a,pos⟩ := Escape.table_value r x y
  obtain ⟨b,_,neg,_⟩ := dual_value p anc ab false x y
  have key := (sd_pair_dual du x y b).mpr neg
  rcases t with g|g
  · exact ⟨⟨a,pos,.inl ((g dx dy a).1.mp pos)⟩,⟨b,key,.inl ((g dx dy b).2.mp key)⟩⟩
  exact ⟨⟨a,pos,.inr ((g dx dy a).1.mp pos)⟩,⟨b,key,.inr ((g dx dy b).2.mp key)⟩⟩

/-- Composition of the recovered orientations. Two reversals give
    exact preservation, while a single reversal changes the order. -/
theorem ro_sign_chain {s t : Bool} (g : ro_sign_exact Q M s) (k : ro_sign_exact Q N t) :
    ro_sign_exact Q (Chain M N) (s == t) := by
  have join {x y a b u v : X} (l : SameProbes Q x y a b) (r : SameProbes Q a b u v) :
      SameProbes Q x y u v := fun T d => (l T d).trans (r T d)
  rintro x y u v ⟨a,xa,au⟩ ⟨b,yb,bv⟩
  cases s <;> cases t
  · exact join (g xa yb) (k bv au)
  · exact join (g xa yb) (k bv au)
  · exact join (g xa yb) (k au bv)
  exact join (g xa yb) (k au bv)

/-- Every two-step iteration preserves both complete ordered tables. -/
theorem ro_sign_square (du : Partners K L e f o) (h : ∃ a b s t, K a b s ∧ K b a t ∧ s ≠ t)
    (m : ro_sign_motion K L D) (dx : Chain D D x u) (dy : Chain D D y v) (z : X) :
    (K x y z ↔ K u v z) ∧ (L x y z ↔ L u v z) := by
  rcases (ro_sign_global du h m).1 with g|g
  · exact ro_sign_labels du (ro_sign_chain g g dx dy) z
  exact ro_sign_labels du (ro_sign_chain g g dx dy) z

#print axioms ro_sign_exact
#print axioms ro_sign_witness
#print axioms ro_sign_exclusive
#print axioms ro_sign_test
#print axioms ro_sign_global
#print axioms ro_sign_labels
#print axioms ro_sign_tables
#print axioms ro_sign_chain
#print axioms ro_sign_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

