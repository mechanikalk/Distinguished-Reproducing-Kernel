import ReturnCorPlaneCoordinates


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

variable {W : X → Y → Prop}

/-- Arithmetic and adjoint comparison on just the two generated scalar
    lines. Neither ambient line is required to be generated. -/
def cor_plane_axes (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (T : X → Y → Prop) : Prop :=
  cx_ring Q e f R E F (fun x => idc_core Q e f o x ∧ Radial Q e x)
    (fun y => idc_core R E F O y ∧ Radial R E y) T ∧
  (∀ {x y a b}, T x a → T y b → (Adjoint Q e f x y ↔ Adjoint R E F a b))

theorem cor_cp_coeff (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (c : gp_complex Q e f o i x) : idc_core Q e f o x ∧ Radial Q e x := by
  have p := s.1.spine
  obtain ⟨_,_,w,_⟩ := id c
  exact ⟨fun _ h => gp_least s ph h ⟨x,o,p.incidence.axis p.origin w.radial,c,
    o,o,cx_embed p (cx_live p ph).1 (adjoint_zero p),cb_zero,cb_zero⟩,w.radial⟩

theorem cor_axes_lift (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    cor_plane_axes Q e f o R E F O (cx_lift Q e f i R E F I T) := by
  refine ⟨⟨?_,?_,?_,gp_lift_sum s t ph pk m,gp_lift_product s t ph pk m⟩,?_⟩
  · rintro x y ⟨a,b,c,d,g,j,u,v⟩
    exact ⟨cor_cp_coeff s ph ⟨a,b,g,(m.1 u).1,(m.1 v).1⟩,
      cor_cp_coeff t pk ⟨c,d,j,(m.1 u).2,(m.1 v).2⟩⟩
  · rintro x ⟨c,rx⟩
    obtain ⟨y,l⟩ := (gp_lift_range t pk (I:=i) (cx_reverse m) x).mpr
      (cor_cp_axis s rx ((cor_cp_point h s ph x).mp c))
    exact ⟨y,cx_reflect l⟩
  · rintro y ⟨c,ry⟩
    exact (gp_lift_range s ph (I:=I) m y).mpr (cor_cp_axis t ry ((cor_cp_point k t pk y).mp c))
  exact fun x y => ⟨gp_lift_star s t ph pk m x y,
    gp_lift_star t s pk ph (cx_reverse m) (cx_reflect x) (cx_reflect y)⟩

theorem cor_axes_fixed (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W) :
    ge_match Q e f o R E F O (fun x y => W x y ∧ Adjoint Q e f x x) := by
  refine ⟨?_,?_,?_,fun a b c => w.1.2.2.2.1 a.1 b.1 c.1,
    fun a b c => w.1.2.2.2.2 a.1 b.1 c.1⟩
  · rintro x y ⟨u,v⟩
    exact ⟨(cor_cp_fixed h s v).mp (w.1.1 u).1.1,
      (cor_cp_fixed k t ((w.2 u u).mp v)).mp (w.1.1 u).2.1⟩
  · intro x c
    have v := cb_real s c
    obtain ⟨y,u⟩ := w.1.2.1 x ⟨(cor_cp_fixed h s v).mpr c,v.1⟩
    exact ⟨y,u,v⟩
  intro y c
  have v := cb_real t c
  obtain ⟨x,u⟩ := w.1.2.2.1 y ⟨(cor_cp_fixed k t v).mpr c,v.1⟩
  exact ⟨x,u,(w.2 u u).mpr v⟩

theorem cor_axes_marks (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W) : W e E ∧ W o O :=
  have d := ge_match_unit s t (cor_axes_fixed h s k t w)
  ⟨d.1.1,d.2.1⟩

theorem cor_axes_single (h : rf_law Q e o) (s : Start Q e f o) (k : rf_law R E O)
    (t : Start R E F O) (w : cor_plane_axes Q e f o R E F O W)
    (a : W x x') (b : W x y') : x'=y' :=
  cx_ring_single s.1.spine t.1.spine w.1 (fun _ v => v.2) (fun _ v => v.2)
    (cor_axes_marks h s k t w).1 a b

#print axioms cor_plane_axes
#print axioms cor_cp_coeff
#print axioms cor_axes_lift
#print axioms cor_axes_fixed
#print axioms cor_axes_marks
#print axioms cor_axes_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

