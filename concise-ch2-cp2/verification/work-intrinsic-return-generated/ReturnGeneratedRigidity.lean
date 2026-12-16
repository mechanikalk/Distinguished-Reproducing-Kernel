import ReturnGeneratedBase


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


variable {W : X → Y → Prop}

/-- Compare the generated scalars only, requiring coverage in both
    directions and preservation and reflection of the two operations. -/
def ge_match (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (T : X → Y → Prop) : Prop :=
  cx_ring Q e f R E F (cb_constructible Q e f o) (cb_constructible R E F O) T

theorem ge_match_unit (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) : T e E ∧ T o O :=
  cx_ring_unit s.1.spine t.1.spine m (fun _ c => (cb_real s c).1)
    (fun _ c => (cb_real t c).1) cb_one cb_one cb_zero cb_zero

theorem ge_match_single (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (xj : T x J) : I = J :=
  cx_ring_single s.1.spine t.1.spine m (fun _ c => (cb_real s c).1)
    (fun _ c => (cb_real t c).1) (ge_match_unit s t m).1 xi xj

theorem ge_match_injective (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yi : T y I) : x = y :=
  ge_match_single t s (cx_reverse m) xi yi

/-- Raw incidence on constructed scalars is an arithmetic consequence.
    The additive opposite used to test incidence is itself constructible. -/
theorem ge_match_incidence (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yj : T y J) : Q x y ↔ R I J := by
  obtain ⟨ee,oo⟩ := ge_match_unit s t m
  have ay := cb_real s (m.1 yj).1
  obtain ⟨z,_,neg⟩ := cx_mirror s.1.spine ay
  obtain ⟨w,zw⟩ := m.2.1 z (cb_neg (m.1 yj).1 neg)
  have opp := (m.2.2.2.1 yj zw oo).mp neg
  exact (cx_reciprocal s (cb_real s (m.1 xi).1).1 ay neg).trans
    ((m.2.2.2.2 xi zw ee).trans
      (cx_reciprocal t (cb_real t (m.1 xi).2).1 (cb_real t (m.1 yj).2) opp).symm)

/-- For a constructed norm the full law supplies a fixed square root.
    Closure under signed roots puts that witness in the comparison's domain. -/
theorem ge_match_positive (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (sx : SquareValue Q e f x) :
    SquareValue R E F I := by
  have p := s.1.spine
  have cx := (m.1 xi).1
  obtain ⟨b,bb⟩ := (ev_square_iff p (cx_ab s)).mp (rf_forward h).2 x (cb_real s cx).1
  have cb := cb_real_root h s cx (sy_fixed p (cx_ab s) sx bb) bb
  obtain ⟨j,bj⟩ := m.2.1 b cb
  exact ⟨j,j,cb_real t (m.1 bj).2,(m.2.2.2.2 bj bj xi).mp bb⟩

theorem ge_match_gap (s : Start Q e f o) (cx : cb_constructible Q e f o x)
    (cy : cb_constructible Q e f o y) (add : Plus Q e f x d y) :
    cb_constructible Q e f o d := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨a,_,neg⟩ := cx_mirror p (cb_real s cx)
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1
  exact cb_add (cb_neg cx neg) cy
    (add_chain p (g.commute p.origin neg) add (g.commute p.origin (g.plus_zero rd p.origin)))

theorem ge_match_order (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yj : T y J) (le : NormBelow Q e f x y) :
    NormBelow R E F I J := by
  obtain ⟨d,sd,add⟩ := le
  have cd := ge_match_gap s (m.1 xi).1 (m.1 yj).1 add
  obtain ⟨k,dk⟩ := m.2.1 d cd
  exact ⟨k,ge_match_positive h s t m dk sd,(m.2.2.2.1 xi dk yj).mp add⟩

/-- Reflection uses total comparison on the source and antisymmetry on
    the destination. The destination need only have a starting frame. -/
theorem ge_match_order_iff (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (xi : T x I) (yj : T y J) :
    NormBelow Q e f x y ↔ NormBelow R E F I J := by
  refine ⟨ge_match_order h s t m xi yj,?_⟩
  intro le
  have p := s.1.spine
  have ax := cb_real s (m.1 xi).1
  have ay := cb_real s (m.1 yj).1
  obtain ⟨d,add⟩ := (Seed.moves p.incidence p.moves).solve p.origin ax.1 ay.1
  have sign := cb_sign h s (norm_fixed_gap p ax ay add)
  rcases (positive_coverage_gap p add).mpr sign with xy|yx
  · exact xy
  have ij := norm_antisymm t.1.spine le (ge_match_order h s t m yj xi yx)
  have eq := ge_match_injective s t m xi (ij.symm ▸ yj : T y I)
  exact eq ▸ norm_refl p ax.1

/-- At each construction, the two comparisons share an image. The
    nonnegative square-root step uses the cone already forced by return. -/
theorem ge_match_common (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : ge_match Q e f o R E F O W)
    (hx : cb_constructible Q e f o x) : ∃ y, T x y ∧ W x y := by
  have q := t.1.spine
  have cd : Abelian R E F := cx_ab t
  obtain ⟨me,mz⟩ := ge_match_unit s t m
  obtain ⟨ne,nz⟩ := ge_match_unit s t n
  refine hx (fun x => ∃ y, T x y ∧ W x y) ⟨O,mz,nz⟩ ⟨E,me,ne⟩ ?_ ?_ ?_ ?_ ?_
  · rintro a b c ⟨i,mi,ni⟩ ⟨j,mj,nj⟩ k
    have pc := cb_add (m.1 mi).1 (m.1 mj).1 k
    obtain ⟨u,mu⟩ := m.2.1 c pc
    obtain ⟨v,nv⟩ := n.2.1 c pc
    have l := (m.2.2.2.1 mi mj mu).mp k
    have r := (n.2.2.2.1 ni nj nv).mp k
    exact ⟨u,mu,(q.incidence.single q.moves r l) ▸ nv⟩
  · rintro a b ⟨i,mi,ni⟩ k
    have pb := cb_neg (m.1 mi).1 k
    obtain ⟨u,mu⟩ := m.2.1 b pb
    obtain ⟨v,nv⟩ := n.2.1 b pb
    have l := (m.2.2.2.1 mi mu mz).mp k
    have r := (n.2.2.2.1 ni nv nz).mp k
    exact ⟨u,mu,((Seed.moves q.incidence q.moves).cancel q.origin r l) ▸ nv⟩
  · rintro a b c ⟨i,mi,ni⟩ ⟨j,mj,nj⟩ k
    have pc := cb_mul (m.1 mi).1 (m.1 mj).1 k
    obtain ⟨u,mu⟩ := m.2.1 c pc
    obtain ⟨v,nv⟩ := n.2.1 c pc
    have l := (m.2.2.2.2 mi mj mu).mp k
    have r := (n.2.2.2.2 ni nj nv).mp k
    exact ⟨u,mu,(q.incidence.rays.single r l) ▸ nv⟩
  · rintro a b ⟨i,mi,ni⟩ k
    have pb := cb_inv (m.1 mi).1 k
    obtain ⟨u,mu⟩ := m.2.1 b pb
    obtain ⟨v,nv⟩ := n.2.1 b pb
    have l := (m.2.2.2.2 mi mu me).mp k
    have r := (n.2.2.2.2 ni nv ne).mp k
    have ii := (live_factors q ((q.incidence.projective_times q.moves _ _ _).mpr l) q.unit).1
    exact ⟨u,mu,(q.cancel_right ii (cd r) (cd l)) ▸ nv⟩
  · rintro a b ⟨i,mi,ni⟩ sb k
    have pb := cb_root (m.1 mi).1 sb k
    obtain ⟨u,mu⟩ := m.2.1 b pb
    obtain ⟨v,nv⟩ := n.2.1 b pb
    have l := (m.2.2.2.2 mu mu mi).mp k
    have r := (n.2.2.2.2 nv nv ni).mp k
    have su := ge_match_positive h s t m mu sb
    have sv := ge_match_positive h s t n nv sb
    exact ⟨u,mu,(ordered_heat_root_unique q cd sv su r l) ▸ nv⟩

/-- Pointwise uniqueness includes all pairs outside the generated part,
    since either comparison can only relate constructed scalars. -/
theorem ge_match_agreement (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : ge_match Q e f o R E F O W)
    (x : X) (y : Y) : T x y ↔ W x y := by
  constructor
  · intro xy
    obtain ⟨u,mu,nu⟩ := ge_match_common h s t m n (m.1 xy).1
    exact (ge_match_single s t m mu xy) ▸ nu
  intro xy
  obtain ⟨u,mu,nu⟩ := ge_match_common h s t m n (n.1 xy).1
  exact (ge_match_single s t n nu xy) ▸ mu

/-- A full comparison, if supplied, must restrict to exactly the unique
    comparison on the generated part. -/
theorem ge_match_restrict (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (n : cx_fixed Q e f R E F W)
    (x : X) (y : Y) : T x y ↔ W x y ∧ cb_constructible Q e f o x := by
  refine ge_match_agreement h s t m
    (W:=fun a b => W a b ∧ cb_constructible Q e f o a) ?_ x y
  refine ⟨fun q => ⟨q.2,cb_transport h s t n q.1 q.2⟩,?_,?_,
    fun a b c => n.2.2.2.1 a.1 b.1 c.1,
    fun a b c => n.2.2.2.2 a.1 b.1 c.1⟩
  · intro a ca
    obtain ⟨b,ab⟩ := n.2.1 a (cb_real s ca)
    exact ⟨b,ab,ca⟩
  intro b cb
  obtain ⟨a,ab⟩ := n.2.2.1 b (cb_real t cb)
  exact ⟨a,ab,(cb_transport_iff h k s t n ab).mpr cb⟩

#print axioms ge_match
#print axioms ge_match_unit
#print axioms ge_match_single
#print axioms ge_match_injective
#print axioms ge_match_incidence
#print axioms ge_match_positive
#print axioms ge_match_gap
#print axioms ge_match_order
#print axioms ge_match_order_iff
#print axioms ge_match_common
#print axioms ge_match_agreement
#print axioms ge_match_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
