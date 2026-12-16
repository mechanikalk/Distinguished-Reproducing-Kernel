import ReturnSubplaneLogic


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

/-- A predicate containing the unit and closed under the indicated
    geometric constructions. A square includes every one of its roots.
    These clauses describe a test predicate in a leastness theorem. -/
def gp_closed (Q : X → X → Prop) (e f o : X) (U : X → Prop) :=
  U e ∧
  (∀ {a b c}, U a → U b → Plus Q e f a b c → U c) ∧
  (∀ {a b}, U a → Plus Q e f a b o → U b) ∧
  (∀ {a b c}, U a → U b → Times Q e f a b c → U c) ∧
  (∀ {a b}, U a → Times Q e f a b e → U b) ∧
  (∀ {a b}, U a → Times Q e f b b a → U b) ∧
  ∀ {a b z}, U a → U b → Grid Q e f a b z → U z

theorem gp_negated (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') (a : Plus R E F x' y' O) : ∃ y, T y y' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨y,b⟩ := (Seed.moves p.incidence p.moves).solve p.origin (gp_left m i) (zero_axis p.origin)
  obtain ⟨_,j⟩ := gp_total m ((p.incidence.projective_plus p.moves _ _ _).mpr b).2.1
  have r := (gp_add m i j (gp_zero s t m)).mp b
  exact ⟨y,((Seed.moves q.incidence q.moves).cancel q.origin r a) ▸ j⟩

theorem gp_inverted (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') (a : Times R E F x' y' E) : ∃ y, T y y' := by
  have p := s.1.spine
  have q := t.1.spine
  have nz := (live_factors q ((q.incidence.projective_times q.moves _ _ _).mpr a) q.unit).1
  obtain ⟨y,r,_,b,_⟩ := p.two_sided_inverse (gp_left m i) (fun z => nz ((gp_origin s t m i).mp z))
  obtain ⟨_,j⟩ := gp_total m r
  have k := (gp_mul m i j (gp_one m)).mp b
  exact ⟨y,(q.cancel_right nz (cx_ab t k) (cx_ab t a)) ▸ j⟩

/-- The returning source supplies one root. The only other possibility
    in the larger plane is its geometric negative. -/
theorem gp_roots (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') (a : Times R E F y' y' x') : ∃ y, T y y' := by
  obtain ⟨y,b⟩ := (ev_square_iff s.1.spine (cx_ab s)).mp (rf_forward h).2 x (gp_left m i)
  obtain ⟨w,j⟩ := gp_total m (product_axes b).1
  have k := (gp_mul m j j i).mp b
  rcases (ordered_heat_square_sign t.1.spine (cx_ab t) k a).mp rfl with eq|neg
  · exact ⟨y,eq ▸ j⟩
  exact gp_negated s t m j neg

theorem gp_grid_closed (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) :
    gp_closed R E F O (fun y => ∃ x, gp_grid Q e f R E F T x y) := by
  have p := s.1.spine
  have q := t.1.spine
  have lift {z : Y} (w : ∃ x, T x z) : ∃ x, gp_grid Q e f R E F T x z := by
    obtain ⟨x,a⟩ := w
    exact ⟨x,gp_grid_axis s t m a⟩
  refine ⟨lift ⟨_,gp_one m⟩,?_,?_,?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨_,g⟩ ⟨_,j⟩ k
    have w := (q.incidence.projective_plus q.moves _ _ _).mpr k
    obtain ⟨_,b,_⟩ := gp_logic_sum s t m (gp_grid_right s t m g w.1) (gp_grid_right s t m j w.2.1) w
    exact lift ⟨_,b⟩
  · rintro _ _ ⟨_,g⟩ k
    exact lift (gp_negated s t m (gp_grid_right s t m g
      ((q.incidence.projective_plus q.moves _ _ _).mpr k).1) k)
  · rintro _ _ _ ⟨_,g⟩ ⟨_,j⟩ k
    have w := (q.incidence.projective_times q.moves _ _ _).mpr k
    obtain ⟨_,b,_⟩ := gp_logic_product s t m (gp_grid_right s t m g w.1) (gp_grid_right s t m j w.2.1) w
    exact lift ⟨_,b⟩
  · rintro _ _ ⟨_,g⟩ k
    exact lift (gp_inverted s t m (gp_grid_right s t m g (product_axes k).1) k)
  · rintro _ _ ⟨_,g⟩ k
    exact lift (gp_roots h s t m (gp_grid_right s t m g (product_axis k)) k)
  rintro _ _ _ ⟨a,g⟩ ⟨b,j⟩ k
  have i := gp_grid_right s t m g k.1
  have l := gp_grid_right s t m j k.2.1
  obtain ⟨z,c⟩ := p.incidence.make p.moves (gp_left m i) (gp_left m l)
  exact ⟨z,a,b,_,_,c,k,i,l⟩

#print axioms gp_closed
#print axioms gp_negated
#print axioms gp_inverted
#print axioms gp_roots
#print axioms gp_grid_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
