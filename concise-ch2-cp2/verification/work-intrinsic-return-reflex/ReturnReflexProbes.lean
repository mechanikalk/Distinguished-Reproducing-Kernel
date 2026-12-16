import ReturnExposureSigned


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

/-- At a tested position the change and each dilation need one
    common output row, in either order. -/
def rf_test (Q M : X → X → Prop) (x : X) :=
  ∀ {u}, M x u → ∀ D, Dilation Q D →
    ∃ a v b, D x a ∧ M a v ∧ D u b ∧ SameRow Q v b

/-- Transport bare incidence. Only the two reference positions are
    tested for consistency with the changes of scale. -/
def rf_pull (Q M : X → X → Prop) (e b : X) :=
  (∀ x, ∃ u, M x u) ∧ (∀ k, ∃ j, ∀ {x u}, M x u → (Q x j ↔ Q u k)) ∧
    rf_test Q M e ∧ rf_test Q M b

theorem rf_cross (p : Spine Q e f o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) : ¬ Aligned Q e b := by
  intro a
  have move {z : X} (r : Radial Q e z) : ev_step Q o e z :=
    ev_observe p ⟨_,_,ev_radial p r,((sum_laws p).reversible.zero p.origin z).1⟩
  have be : ev_link Q e b e e := fun _ h r =>
    h.2.1 e o e (move (.inl rfl)) (h.2.1 e b o (ev_back (move ((p.aligned_axis b).mp a))) r)
  have ob : ev_link Q o b b b := by
    intro A h
    refine h.1 o b b ?_
    intro k q t rt
    exact ⟨fun r => (p.origin _ r).elim,fun r => (q t rt r).elim⟩
  have eq := cal o (zero_axis p.origin) (ev_trans be (ev_trans (ev_flat Q e b) (ev_reverse ob)))
  exact p.unit (eq ▸ p.origin)

theorem rf_read (p : Spine Q e f o) (t : rf_test Q M x)
    (h : ∀ {w v}, M w v → (Q w j ↔ Q v k)) (m : M x u) :
    SameProbes Q x j u k := by
  apply ro_sign_flip p
  intro D d
  obtain ⟨a,v,b,da,av,db,vb⟩ := t m D d
  exact (probe_hit_row p.symmetric d da (fun _ => Iff.rfl)).trans
    ((h av).trans ((vb k).trans (probe_hit_row p.symmetric d db (fun _ => Iff.rfl)).symm))

theorem rf_move (p : Spine Q e f o) (s : SameProbes Q x j u k)
    (d : Dilation Q D) (ja : D j a) (kc : D k c) : SameProbes Q x a u c := by
  obtain ⟨z,de⟩ := d.total e
  obtain ⟨_,ra,g,_⟩ := pair_value p j x
  have r := (probe_pair p (ro_sign_flip p s) _).mp g
  obtain ⟨_,prod⟩ := p.product (d.ray de) ra
  have sa := (ev_scale_iff p d de).mp (show ev_apply Q D j a from ⟨_,ja,fun _ => Iff.rfl⟩)
  have sc := (ev_scale_iff p d de).mp (show ev_apply Q D k c from ⟨_,kc,fun _ => Iff.rfl⟩)
  exact ro_sign_flip p ((probe_equal p (scale_pairing_left p sa g prod)
    (scale_pairing_left p sc r prod)).mpr rfl)

theorem rf_test_of (p : Spine Q e f o) (m : ev_pull Q M) (x : X) : rf_test Q M x := by
  intro u xu D d
  obtain ⟨z,de⟩ := d.total e
  obtain ⟨a,da⟩ := d.total x
  obtain ⟨b,db⟩ := d.total u
  obtain ⟨v,av⟩ := m.1 a
  have sa := (ev_scale_iff p d de).mp (show ev_apply Q D x a from ⟨_,da,fun _ => Iff.rfl⟩)
  have sb := (ev_scale_iff p d de).mp (show ev_apply Q D u b from ⟨_,db,fun _ => Iff.rfl⟩)
  exact ⟨a,v,b,da,av,db,pj_same p (ev_pull_scale p m xu av sa) sb⟩

theorem rf_pull_of (p : Spine Q e f o) (m : ev_pull Q M) : rf_pull Q M e b := by
  refine ⟨m.1,?_,rf_test_of p m e,rf_test_of p m b⟩
  intro k
  obtain ⟨j,r⟩ := m.2 k
  exact ⟨j,fun xu => (identity_probe _ _).symm.trans
    ((r xu Eq (identity_dilation Q)).trans (identity_probe _ _))⟩

/-- Every change pulling back incidence and passing the two local
    checks reproduces all scaled probes, even with coincident images. -/
theorem rf_pull_iff (p : Spine Q e f o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) :
    rf_pull Q M e b ↔ ev_pull Q M := by
  refine ⟨?_,rf_pull_of p⟩
  rintro ⟨total,back,te,tb⟩
  have cross := rf_cross p cal
  have nb : ¬ Origin Q b := fun h => cross ⟨_,zero_axis h,fun _ => Iff.rfl⟩
  refine ⟨total,?_⟩
  intro k
  obtain ⟨j,r⟩ := back k
  refine ⟨j,?_⟩
  intro x u m D d
  obtain ⟨a,ja⟩ := d.total j
  obtain ⟨c,kc⟩ := d.total k
  obtain ⟨l,g⟩ := back c
  have same {y : X} (ny : ¬ Origin Q y) (t : rf_test Q M y) : Same Q y a l := by
    obtain ⟨v,yv⟩ := total y
    have left := rf_move p (rf_read p t r yv) d ja kc
    have right := rf_read p t g yv
    exact probe_pencil p ny (ro_sign_flip p (fun T z => (left T z).trans (right T z).symm))
  have row := p.separates p.unit nb cross (same p.unit te) (same nb tb)
  have hit : Q l x ↔ Q c u :=
    ⟨fun h => p.symmetric ((g m).mp (p.symmetric h)),fun h => p.symmetric ((g m).mpr (p.symmetric h))⟩
  exact (probe_hit_row p.symmetric d ja (fun _ => Iff.rfl)).trans
    ((row x).trans (hit.trans (probe_hit_row p.symmetric d kc (fun _ => Iff.rfl)).symm))

#print axioms rf_test
#print axioms rf_pull
#print axioms rf_cross
#print axioms rf_read
#print axioms rf_move
#print axioms rf_test_of
#print axioms rf_pull_of
#print axioms rf_pull_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
