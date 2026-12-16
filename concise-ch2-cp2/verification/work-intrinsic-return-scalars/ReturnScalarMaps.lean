import ReturnScalarBase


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

/-- Multiplication and coverage alone identify the neutral and absorbing
    elements, even if several images of a scalar were initially possible. -/
theorem cx_ring_unit (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_ring Q e f R E F U V T)
    (ru : ∀ x, U x → Radial Q e x) (rv : ∀ y, V y → Radial R E y)
    (ue : U e) (ve : V E) (uo : U o) (vo : V O) : T e E ∧ T o O := by
  obtain ⟨i,ei⟩ := m.2.1 e ue
  obtain ⟨x,xe⟩ := m.2.2.1 E ve
  have h := (m.2.2.2.2 ei xe xe).mp (p.unit_left (ru x (m.1 xe).1))
  have hi := q.incidence.rays.single h (q.unit_right (rv i (m.1 ei).2))
  obtain ⟨j,oj⟩ := m.2.1 o uo
  obtain ⟨y,yo⟩ := m.2.2.1 O vo
  have k := (m.2.2.2.2 oj yo oj).mp (p.times_zero_left (ru y (m.1 yo).1))
  have hj := q.incidence.rays.single k (q.times_zero_right (rv j (m.1 oj).2))
  exact ⟨hi.symm ▸ ei,hj ▸ oj⟩

theorem cx_field_unit (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F T) : T e E ∧ T o O :=
  cx_ring_unit p q m.1 (fun _ r => r) (fun _ r => r) (.inl rfl) (.inl rfl)
    (zero_axis p.origin) (zero_axis q.origin)

theorem cx_fixed_unit (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_fixed Q e f R E F T) : T e E ∧ T o O :=
  cx_ring_unit p q m (fun _ r => r.1) (fun _ r => r.1)
    (adjoint_unit p) (adjoint_unit q) (adjoint_zero p) (adjoint_zero q)

theorem cx_ring_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_ring Q e f R E F U V T)
    (ru : ∀ x, U x → Radial Q e x) (rv : ∀ y, V y → Radial R E y)
    (ee : T e E) (xu : T x I) (xv : T x J) : I=J :=
  q.incidence.rays.single (q.unit_left (rv I (m.1 xu).2))
    ((m.2.2.2.2 ee xu xv).mp (p.unit_left (ru x (m.1 xu).1)))

theorem cx_field_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F T) (xu : T x I) (xv : T x J) : I=J :=
  cx_ring_single p q m.1 (fun _ r => r) (fun _ r => r) (cx_field_unit p q m).1 xu xv

theorem cx_fixed_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_fixed Q e f R E F T) (xu : T x I) (xv : T x J) : I=J :=
  cx_ring_single p q m (fun _ r => r.1) (fun _ r => r.1) (cx_fixed_unit p q m).1 xu xv

theorem cx_field_injective (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_field Q e f R E F T) (xu : T x I) (yu : T y I) : x=y :=
  cx_field_single q p (cx_flip m) xu yu

theorem cx_fixed_injective (p : Spine Q e f o) (q : Spine R E F O)
    (m : cx_fixed Q e f R E F T) (xu : T x I) (yu : T y I) : x=y :=
  cx_fixed_single q p (cx_reverse m) xu yu

/-- Restrict an incidence bridge to corresponding reference lines. Its
    second frame vectors may be unrelated. -/
theorem cx_field_of (s : Start Q e f o) (t : Start R E F O)
    (d : Bridge Q R T) (ea : T e E) : ∃ G, cx_field Q e f R E F G := by
  have p := s.1.spine
  have q := t.1.spine
  have a : DistinctAxis Q e := s.1.axis
  have b : DistinctAxis R E := t.1.axis
  refine ⟨fun x y => Radial Q e x ∧ T x y,
    ⟨fun h => ⟨h.1,(ir_carry_radial a b d ea h.2).mp h.1⟩,?_,?_,?_,?_⟩,?_⟩
  · intro x r
    obtain ⟨y,i⟩ := d.left x
    exact ⟨y,r,i⟩
  · intro y r
    obtain ⟨x,i⟩ := d.right y
    exact ⟨x,(ir_carry_radial a b d ea i).mpr r,i⟩
  · intro x y z i j k xi yj zk
    exact (p.incidence.projective_plus p.moves x y z).symm.trans
      ((ir_carry_plus a b d ea xi.2 yj.2 zk.2).trans (q.incidence.projective_plus q.moves i j k))
  · intro x y z i j k xi yj zk
    exact (p.incidence.projective_times p.moves x y z).symm.trans
      ((ir_carry_times a b d ea xi.2 yj.2 zk.2).trans (q.incidence.projective_times q.moves i j k))
  intro x y i j xi yj
  have l := (ir_carry_star a b d ea xi.2 yj.2)
  exact ((projective_star_iff p).trans (conjugate_iff p s.from_contact)).symm.trans
    (l.trans ((projective_star_iff q).trans (conjugate_iff q t.from_contact)))

#print axioms cx_ring_unit
#print axioms cx_field_unit
#print axioms cx_fixed_unit
#print axioms cx_ring_single
#print axioms cx_field_single
#print axioms cx_fixed_single
#print axioms cx_field_injective
#print axioms cx_fixed_injective
#print axioms cx_field_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
