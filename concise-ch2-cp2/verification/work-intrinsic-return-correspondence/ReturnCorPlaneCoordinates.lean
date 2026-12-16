import ReturnCorPlaneRoots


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

theorem cor_cp_add (s : Start Q e f o)
    (cx : gp_complex Q e f o i x) (cy : gp_complex Q e f o i y)
    (xy : Plus Q e f x y z) : gp_complex Q e f o i z := by
  obtain ⟨_,_,g,ca,cb⟩ := cx
  obtain ⟨_,_,l,cc,cd⟩ := cy
  obtain ⟨_,_,⟨ac,bd⟩,w⟩ := (g.plus_iff s.1.spine l).mp xy
  exact ⟨_,_,w,cb_add ca cc ac,cb_add cb cd bd⟩

theorem cor_cp_neg (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (cx : gp_complex Q e f o i x) (xy : Plus Q e f x y o) : gp_complex Q e f o i y := by
  have p := s.1.spine
  obtain ⟨_,_,g,ca,cb⟩ := cx
  obtain ⟨_,_,l⟩ := cartesian_exists p (cx_ab s) ph
    ((p.incidence.projective_plus p.moves _ _ _).mpr xy).2.1
  have z := cx_embed p (cx_live p ph).1 (adjoint_zero p)
  obtain ⟨ac,bd⟩ := (cx_add p (cx_ab s) ph g l z).mp xy
  exact ⟨_,_,l,cb_neg ca ac,cb_neg cb bd⟩

theorem cor_cp_mul (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (cx : gp_complex Q e f o i x) (cy : gp_complex Q e f o i y)
    (xy : Times Q e f x y z) : gp_complex Q e f o i z := by
  obtain ⟨_,_,g,ca,cb⟩ := cx
  obtain ⟨_,_,l,cc,cd⟩ := cy
  obtain ⟨_,_,⟨_,_,_,_,ac,bd,ad,bc,sub,sum⟩,w⟩ := (g.times_iff s.1.spine (cx_ab s) ph l).mp xy
  exact ⟨_,_,w,ge_match_gap s (cb_mul cb cd bd) (cb_mul ca cc ac) sub,
    cb_add (cb_mul ca cd ad) (cb_mul cb cc bc) sum⟩

theorem cor_cp_star (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (cx : gp_complex Q e f o i x) (xy : Adjoint Q e f x y) : gp_complex Q e f o i y := by
  obtain ⟨_,_,g,ca,cb⟩ := cx
  obtain ⟨_,neg,l⟩ := g.neg_component s.1.spine (unit_central (cx_ab s)) ph xy
  exact ⟨_,_,l,ca,cb_neg cb neg⟩

theorem cor_cp_axis (s : Start Q e f o) (rx : Radial Q e x) (cx : gp_point Q e f o i x) :
    gp_complex Q e f o i x := by
  have p := s.1.spine
  obtain ⟨_,_,g,ca,_⟩ := cx
  have eq := (p.incidence.coords p.moves g (p.incidence.axis p.origin rx) (fun _ => Iff.rfl)).1
  exact eq ▸ ca

theorem cor_cp_closed (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i) :
    gp_closed Q e f o (gp_point Q e f o i) := by
  have p := s.1.spine
  have ri := (cx_live p ph).1
  have lift {x} (c : gp_complex Q e f o i x) : gp_point Q e f o i x := by
    obtain ⟨_,_,g,_⟩ := id c
    exact ⟨x,o,p.incidence.axis p.origin g.radial,c,
      o,o,cx_embed p ri (adjoint_zero p),cb_zero,cb_zero⟩
  refine ⟨lift ⟨_,_,cx_embed p ri (adjoint_unit p),cb_one,cb_zero⟩,?_,?_,?_,?_,?_,?_⟩
  · intro a b c u v k
    have w := (p.incidence.projective_plus p.moves _ _ _).mpr k
    exact lift (cor_cp_add s (cor_cp_axis s w.1 u) (cor_cp_axis s w.2.1 v) k)
  · intro a b u k
    have w := (p.incidence.projective_plus p.moves _ _ _).mpr k
    exact lift (cor_cp_neg s ph (cor_cp_axis s w.1 u) k)
  · intro a b c u v k
    have w := product_axes k
    exact lift (cor_cp_mul s ph (cor_cp_axis s w.1 u) (cor_cp_axis s w.2 v) k)
  · exact fun u k => lift (cor_cp_inv s ph (cor_cp_axis s (product_axes k).1 u) k)
  · exact fun u k => lift (cor_cp_root h s ph (cor_cp_axis s (product_axis k) u) k)
  exact fun u v k => ⟨_,_,k,cor_cp_axis s k.1 u,cor_cp_axis s k.2.1 v⟩

/-- The least point predicate equals the generated coordinate plane.
    The proof is internal to the one given frame, for either phase. -/
theorem cor_cp_point (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (x : X) : idc_core Q e f o x ↔ gp_point Q e f o i x :=
  ⟨fun v => v _ (cor_cp_closed h s ph),fun g _ u => gp_least s ph u g⟩

theorem cor_cp_fixed (h : rf_law Q e o) (s : Start Q e f o) (v : Adjoint Q e f x x) :
    idc_core Q e f o x ↔ cb_constructible Q e f o x := by
  have p := s.1.spine
  obtain ⟨i,ph⟩ := cx_phase h s
  have rx := cx_embed p (cx_live p ph).1 v
  constructor
  · intro c
    obtain ⟨_,_,g,ca,_⟩ := cor_cp_axis s v.1 ((cor_cp_point h s ph x).mp c)
    exact (cx_unique p (cx_ab s) ph g rx).1 ▸ ca
  intro c
  exact c _ (gp_marks s ph (idc_closed Q e f o)).1 (idc_unit Q e f o)
    (idc_closed Q e f o).2.1 (idc_closed Q e f o).2.2.1 (idc_closed Q e f o).2.2.2.1
    (idc_closed Q e f o).2.2.2.2.1 (fun a _ r => (idc_closed Q e f o).2.2.2.2.2.1 a r)

#print axioms cor_cp_add
#print axioms cor_cp_neg
#print axioms cor_cp_mul
#print axioms cor_cp_star
#print axioms cor_cp_axis
#print axioms cor_cp_closed
#print axioms cor_cp_point
#print axioms cor_cp_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

