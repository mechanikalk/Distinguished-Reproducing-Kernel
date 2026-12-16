import ReturnInducedSlice
import ReturnSubplaneRecord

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

/-- The intersection is a predicate on the original point type. -/
def idc_core (Q : X → X → Prop) (e f o x : X) :=
  ∀ U, gp_closed Q e f o U → U x

theorem idc_unit (Q : X → X → Prop) (e f o : X) : idc_core Q e f o e :=
  fun _ c => c.1

theorem idc_closed (Q : X → X → Prop) (e f o : X) :
    gp_closed Q e f o (idc_core Q e f o) :=
  ⟨idc_unit Q e f o,fun a b t _ u => u.2.1 (a _ u) (b _ u) t,
    fun a t _ u => u.2.2.1 (a _ u) t,
    fun a b t _ u => u.2.2.2.1 (a _ u) (b _ u) t,
    fun a t _ u => u.2.2.2.2.1 (a _ u) t,
    fun a t _ u => u.2.2.2.2.2.1 (a _ u) t,
    fun a b t _ u => u.2.2.2.2.2.2 (a _ u) (b _ u) t⟩

theorem idc_cover (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ x, idc_core Q e f o x) ↔ ge_exhaustive Q e f o := by
  apply Iff.trans _ (gp_coverage h s)
  constructor
  · exact fun all U u _ x => all x U u
  exact fun all x => (gp_feedback h s x).mpr (fun U u t => all U u t x)

theorem idc_generate (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (x : X) : idc_core Q e f o x := by
  intro U u
  obtain ⟨i,ph⟩ := cx_phase h s
  have p := s.1.spine
  have scalar {z : X} (r : Radial Q e z) : gp_complex Q e f o i z := by
    obtain ⟨a,b,w⟩ := cartesian_exists p (cx_ab s) ph r
    exact ⟨a,b,w,gen a w.realPart,gen b w.imagPart⟩
  obtain ⟨a,b,g⟩ := p.cover x
  exact gp_least s ph u ⟨a,b,g,scalar g.1,scalar g.2.1⟩

/-- Pull the target predicate back by requiring membership at all images.
The argument works on labels, even if several have the same row. -/
theorem idc_preimage (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (v : gp_closed R E F O V) :
    gp_closed Q e f o (fun x => ∀ y, gp_grid Q e f R E F T x y → V y) := by
  have p := s.1.spine
  have tot := gp_grid_total s t m
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro y g
    exact gp_single m (gp_one m) (gp_grid_left s t m g (.inl rfl)) ▸ v.1
  · intro a b c ha hb add z g
    obtain ⟨x,ax⟩ := tot a
    obtain ⟨y,by'⟩ := tot b
    have r := (p.incidence.projective_plus p.moves _ _ _).mpr add
    exact v.2.1 (ha x ax) (hb y by') ((gp_add m (gp_grid_left s t m ax r.1)
      (gp_grid_left s t m by' r.2.1) (gp_grid_left s t m g r.2.2.1)).mp add)
  · intro a b ha add y g
    obtain ⟨x,ax⟩ := tot a
    have r := (p.incidence.projective_plus p.moves _ _ _).mpr add
    exact v.2.2.1 (ha x ax) ((gp_add m (gp_grid_left s t m ax r.1)
      (gp_grid_left s t m g r.2.1) (gp_zero s t m)).mp add)
  · intro a b c ha hb mul z g
    obtain ⟨x,ax⟩ := tot a
    obtain ⟨y,by'⟩ := tot b
    have r := product_axes mul
    exact v.2.2.2.1 (ha x ax) (hb y by') ((gp_mul m (gp_grid_left s t m ax r.1)
      (gp_grid_left s t m by' r.2) (gp_grid_left s t m g (product_axis mul))).mp mul)
  · intro a b ha mul y g
    obtain ⟨x,ax⟩ := tot a
    have r := product_axes mul
    exact v.2.2.2.2.1 (ha x ax) ((gp_mul m (gp_grid_left s t m ax r.1)
      (gp_grid_left s t m g r.2) (gp_one m)).mp mul)
  · intro a b ha sq y g
    obtain ⟨x,ax⟩ := tot a
    have l := gp_grid_left s t m g (product_axes sq).1
    exact v.2.2.2.2.2.1 (ha x ax) ((gp_mul m l l (gp_grid_left s t m ax (product_axis sq))).mp sq)
  rintro a b z ha hb g w ⟨i,j,c,d,k,l,u,r⟩
  obtain ⟨eq,eq'⟩ := p.incidence.coords p.moves g k (fun _ => Iff.rfl)
  subst i j
  exact v.2.2.2.2.2.2 (ha c (gp_grid_axis s t m u)) (hb d (gp_grid_axis s t m r)) l

theorem idc_image (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (gen : ge_exhaustive Q e f o) (m : gp_axis Q e f R E F T) (y : Y) :
    (∃ x, gp_grid Q e f R E F T x y) ↔ idc_core R E F O y := by
  constructor
  · rintro ⟨x,g⟩ V v
    exact idc_generate h s gen x _ (idc_preimage s t m v) y g
  exact fun w => w _ (gp_grid_closed h s t m)

theorem idc_minimal (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (t : Start R E F O) (m : gp_axis Q e f R E F T) :
    let V := idc_core R E F O
    let i : Subtype V := ⟨E,idc_unit R E F O⟩
    let W := idc_trace (gp_grid Q e f R E F T) V
    gp_outputs R E V ∧ Bridge Q (idc_rel R V) W ∧ W e i ∧
    rf_solution (idc_rel R V) i (idc_table (Dual R E true) V) (idc_table (Dual R E false) V) := by
  have im (y : Y) : idc_core R E F O y ↔ ∃ x, gp_grid Q e f R E F T x y :=
    (idc_image h s t gen m y).symm
  refine ⟨?_,idc_graph (gp_grid_total s t m) (gp_grid_edge s t m) im,
    gp_grid_axis s t m (gp_one m),idc_grid h s t m im (idc_unit R E F O)⟩
  intro x y u v sign z w
  exact (im z).mpr (gp_grid_outputs s t m ((im x).mp u) ((im y).mp v) sign z w)

theorem idc_iteration (h : rf_solution Q e K L) (u : cx_frame K e P i' j' o')
    (gen : ge_exhaustive P i' j' o') (k : rf_solution R E C D') (d : Bridge Q R T)
    (ee : T e E) :
    ∀ (W : Type) (A : W → W → Prop) (a b c : W), cx_frame C E A a b c →
      ∀ w, idc_core A a b c w := by
  intro W A a b c v
  have pair := tn_across h k d
  have full := (ge_preserved h k u v ⟨_,d.left,d.right,pair.1.mpr ee,pair.2.mpr ee⟩).mp gen
  exact idc_generate v.1 v.2.1 full

#print axioms idc_generate
#print axioms idc_preimage
#print axioms idc_image
#print axioms idc_core
#print axioms idc_unit
#print axioms idc_closed
#print axioms idc_cover
#print axioms idc_minimal
#print axioms idc_iteration
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
