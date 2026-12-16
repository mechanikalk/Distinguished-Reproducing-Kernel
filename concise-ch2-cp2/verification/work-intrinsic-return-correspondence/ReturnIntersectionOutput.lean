import ReturnIntersectionAxis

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

/-- Addition is closed in either direction in every test predicate. -/
theorem ix_difference (s : Start Q e f o) (v : gp_closed Q e f o U)
    (a : U x) (b : U z) (t : Plus Q e f x y z) : U y := by
  have p := s.1.spine
  have l := Seed.moves p.incidence p.moves
  have r := (p.incidence.projective_plus p.moves _ _ _).mpr t
  obtain ⟨n,neg⟩ := l.solve p.origin r.1 (zero_axis p.origin)
  obtain ⟨_,sum⟩ := l.sum_exists p.origin ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1 t.1
  have eq := p.plus_assoc (l.commute p.origin neg) t (l.commute p.origin
    (l.plus_zero r.2.1 p.origin)) sum
  exact eq.symm ▸ v.2.1 (v.2.2.1 a neg) b sum

/-- Compute the pairing from the original grid readings inside the intersection. -/
theorem ix_pair (s : Start Q e f o) (u : idc_core Q e f o x)
    (v : idc_core Q e f o y) (r : Projective.pairing Q e x y z) : idc_core Q e f o z := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,d,j⟩ := p.cover y
  obtain ⟨ua,ub⟩ := ix_coords s u g
  obtain ⟨vc,vd⟩ := ix_coords s v j
  obtain ⟨_,ci⟩ := adjoint_exists p j.1
  obtain ⟨_,dh⟩ := adjoint_exists p j.2.1
  obtain ⟨_,ak⟩ := p.product g.1 ci.1
  obtain ⟨_,bl⟩ := p.product g.2.1 dh.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ak) (product_axis bl)
  have eq := pair_unique p (pair_grid p g j ci dh ak bl sum) r
  exact eq ▸ cl.2.1 (cl.2.2.2.1 ua (ix_adjoint s vc ci) ak)
    (cl.2.2.2.1 ub (ix_adjoint s vd dh) bl) sum

theorem ix_form (s : Start Q e f o) {sign : Bool} (u : idc_core Q e f o x)
    (v : idc_core Q e f o y) (r : Projective.form Q e sign x y z) : idc_core Q e f o z := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,k,t⟩ := r
  have pa := ix_pair s u v k
  cases sign with
  | true => exact cl.2.1 cl.1 pa ((p.incidence.projective_plus p.moves _ _ _).mp t)
  | false => exact ix_difference s cl pa cl.1 ((p.incidence.projective_plus p.moves _ _ _).mp t)

theorem ix_kernel (s : Start Q e f o) {sign : Bool} (u : idc_core Q e f o x)
    (v : idc_core Q e f o y) (r : Dual Q e sign x y z) : idc_core Q e f o z := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨a,k,t⟩ := r
  have pa := ix_form s u v k
  have cube {b} (c : Cube Q e a b) : idc_core Q e f o b := by
    obtain ⟨_,m,n⟩ := c
    exact cl.2.2.2.1 (cl.2.2.2.1 pa pa ((p.incidence.projective_times p.moves _ _ _).mp m))
      pa ((p.incidence.projective_times p.moves _ _ _).mp n)
  cases sign with
  | true => exact cube t
  | false =>
    obtain ⟨_,c,h⟩ := t
    rcases h with ⟨w,j⟩|inv
    · exact ((p.pin w).trans (p.pin j).symm) ▸ cube c
    exact cl.2.2.2.2.1 (cube c) ((p.incidence.projective_times p.moves _ _ _).mp inv)

theorem ix_metric (s : Start Q e f o) {sign : Bool} (u : idc_core Q e f o x)
    (v : idc_core Q e f o y) (r : Projective.metric Q e sign x y q z) :
    idc_core Q e f o q ∧ idc_core Q e f o z := by
  have p := s.1.spine
  have cl := idc_closed Q e f o
  obtain ⟨_,⟨_,a,_,b,m⟩,_,inv,_,af,_,ab,_,prod,last,diff⟩ := r
  have den := cl.2.2.2.1 (ix_form s u u a) (ix_form s v v b)
    ((p.incidence.projective_times p.moves _ _ _).mp m)
  have reci := cl.2.2.2.2.1 den ((p.incidence.projective_times p.moves _ _ _).mp inv)
  have fa := ix_form s u v af
  have fb := ix_adjoint s fa (((projective_star_iff p).trans (conjugate_iff p s.from_contact)).mp ab)
  have num := cl.2.2.2.1 fa fb ((p.incidence.projective_times p.moves _ _ _).mp prod)
  have zs := cl.2.2.2.1 num reci ((p.incidence.projective_times p.moves _ _ _).mp last)
  exact ⟨ix_difference s cl zs cl.1 ((p.incidence.projective_plus p.moves _ _ _).mp diff),zs⟩

/-- No model, transfer theorem or continuation law is needed for closure
    of the least part under both tables and both defined measurements. -/
theorem ix_outputs (s : Start Q e f o) : gp_outputs Q e (idc_core Q e f o) := by
  rintro _ _ u v _ _ (k|⟨_,m⟩|⟨_,m⟩)
  · exact ix_kernel s u v k
  · exact (ix_metric s u v m).1
  exact (ix_metric s u v m).2

theorem ix_feedback (s : Start Q e f o) (x : X) :
    idc_core Q e f o x ↔ (∀ U, gp_closed Q e f o U → gp_outputs Q e U → U x) :=
  ⟨fun c U u _ => c U u,fun c => c _ (idc_closed Q e f o) (ix_outputs s)⟩

#print axioms ix_difference
#print axioms ix_pair
#print axioms ix_form
#print axioms ix_kernel
#print axioms ix_metric
#print axioms ix_outputs
#print axioms ix_feedback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
