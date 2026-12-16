import ReturnSubplaneRigidityFixed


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

variable {W : X → Y → Prop}

/-- Postcompose a scalar comparison with conjugation in the target. -/
def gp_rigid_conj (R : Y → Y → Prop) (E F : Y) (T : X → Y → Prop)
    (x : X) (y : Y) : Prop := ∃ z, T x z ∧ Adjoint R E F z y

theorem gp_rigid_conjugate (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    gp_axis Q e f R E F (gp_rigid_conj R E F T) := by
  have q := t.1.spine
  have c := cx_conjugate t
  refine ⟨⟨?_,?_,fun _ u => u,?_,?_⟩,?_,?_,⟨E,gp_one m,adjoint_unit q⟩,?_,?_⟩
  · rintro x y ⟨z,u,v⟩
    exact ⟨gp_left m u,x,z,u,v⟩
  · intro x rx
    obtain ⟨z,u⟩ := gp_total m rx
    obtain ⟨y,v⟩ := adjoint_exists q (gp_right m u)
    exact ⟨y,z,u,v⟩
  · rintro _ _ _ _ _ _ ⟨_,a,b⟩ ⟨_,c',d⟩ ⟨_,u,v⟩
    exact (gp_add m a c' u).trans (c.1.2.2.2.1 b d v)
  · rintro _ _ _ _ _ _ ⟨_,a,b⟩ ⟨_,c',d⟩ ⟨_,u,v⟩
    exact (gp_mul m a c' u).trans (c.1.2.2.2.2 b d v)
  · rintro _ _ ⟨_,_,v⟩
    exact v.1
  · rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c',d⟩
    exact (gp_star m a c').trans (c.2 b d)
  · rintro _ _ _ ⟨_,a,b⟩ ⟨_,c',d⟩
    obtain rfl := gp_single m a c'
    exact adjoint_unique q b d
  · rintro _ _ _ ⟨_,a,b⟩ ⟨_,c',d⟩
    obtain rfl := adjoint_unique q (b.reverse q) (d.reverse q)
    exact gp_inj m a c'

/-- Every comparison sends the skew unit to a skew unit. -/
theorem gp_rigid_phase_map (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (ph : AxialPhase Q e f o i) (mi : T i I) :
    AxialPhase R E F O I := by
  obtain ⟨j,adj,mul,add⟩ := ph
  obtain ⟨J,mj⟩ := gp_total m adj.1
  exact ⟨J,(gp_star m mi mj).mp adj,(gp_mul m mi mj (gp_one m)).mp mul,
    (gp_add m mi mj (gp_zero s t m)).mp add⟩

/-- A conjugation changes the orientation, preserving the image subset.
    The witness for a preimage comes from the adjoint on the source. -/
theorem gp_rigid_conj_image (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (y : Y) :
    (∃ x, gp_rigid_conj R E F T x y) ↔ ∃ x, T x y := by
  constructor
  · rintro ⟨x,z,u,v⟩
    obtain ⟨a,k⟩ := adjoint_exists s.1.spine (gp_left m u)
    obtain ⟨b,l⟩ := gp_total m k.1
    exact ⟨a,(adjoint_unique t.1.spine ((gp_star m u l).mp k) v) ▸ l⟩
  rintro ⟨a,l⟩
  obtain ⟨x,k⟩ := adjoint_exists s.1.spine (gp_left m l)
  obtain ⟨z,u⟩ := gp_total m k.1
  exact ⟨x,z,u,((gp_star m l u).mp k).reverse t.1.spine⟩

/-- Given one comparison, the only two possibilities are that comparison
    and its conjugate. They disagree on a skew unit. The target requires
    only a starting frame and may contain additional scalars. -/
theorem gp_rigid_two (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o) (m : gp_axis Q e f R E F T) :
    gp_axis Q e f R E F (gp_rigid_conj R E F T) ∧
    (∃ i I J, AxialPhase Q e f o i ∧ AxialPhase R E F O I ∧ AxialPhase R E F O J ∧
      I ≠ J ∧ Adjoint R E F I J ∧ Plus R E F I J O ∧
      T i I ∧ gp_rigid_conj R E F T i J ∧ ¬ gp_rigid_conj R E F T i I) ∧
    ∀ W, gp_axis Q e f R E F W →
      (∀ x y, W x y ↔ T x y) ∨ (∀ x y, W x y ↔ gp_rigid_conj R E F T x y) := by
  have q := t.1.spine
  have c := gp_rigid_conjugate t m
  obtain ⟨i,ph⟩ := cx_phase h s
  obtain ⟨I,mi⟩ := gp_total m (cx_live s.1.spine ph).1
  have pi := gp_rigid_phase_map s t m ph mi
  obtain ⟨J,ne,ij,pj,all⟩ := cx_phases t pi
  have adj : Adjoint R E F I J := by
    obtain ⟨_,a,_,sum⟩ := pi
    exact (Seed.moves q.incidence q.moves).cancel q.origin sum ij ▸ a
  have cj : gp_rigid_conj R E F T i J := ⟨I,mi,adj⟩
  refine ⟨c,⟨i,I,J,ph,pi,pj,ne,adj,ij,mi,cj,fun ci => ne (gp_single c ci cj)⟩,?_⟩
  intro W n
  obtain ⟨k,ni⟩ := gp_total n (cx_live s.1.spine ph).1
  rcases all k (gp_rigid_phase_map s t n ph ni) with eq|eq
  · exact Or.inl (gp_rigid_phase s t g n m ph (eq ▸ ni) mi)
  exact Or.inr (gp_rigid_phase s t g n c ph (eq ▸ ni) cj)

/-- In particular, adding further scalars to the target cannot make
    the image of a generated source depend on its orientation. -/
theorem gp_rigid_image (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W) (y : Y) :
    (∃ x, W x y) ↔ ∃ x, T x y := by
  rcases (gp_rigid_two h s t g m).2.2 W n with same|flip
  · exact exists_congr fun x => same x y
  exact (exists_congr fun x => flip x y).trans (gp_rigid_conj_image s t m y)

#print axioms gp_rigid_conj
#print axioms gp_rigid_conjugate
#print axioms gp_rigid_phase_map
#print axioms gp_rigid_conj_image
#print axioms gp_rigid_two
#print axioms gp_rigid_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
