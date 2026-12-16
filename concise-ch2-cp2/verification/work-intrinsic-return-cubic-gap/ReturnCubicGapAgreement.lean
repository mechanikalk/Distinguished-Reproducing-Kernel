import ReturnScalarRecord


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


variable {S : X → Y → Prop}

/-- The scalars obtained from zero and one by field operations and taking
    nonnegative square roots. Only relational operations on the source occur. -/
def cb_constructible (Q : X → X → Prop) (e f o x : X) : Prop :=
  ∀ U : X → Prop, U o → U e →
    (∀ {a b c}, U a → U b → Plus Q e f a b c → U c) →
    (∀ {a b}, U a → Plus Q e f a b o → U b) →
    (∀ {a b c}, U a → U b → Times Q e f a b c → U c) →
    (∀ {a b}, U a → Times Q e f a b e → U b) →
    (∀ {a b}, U a → SquareValue Q e f b → Times Q e f b b a → U b) → U x

theorem cb_zero : cb_constructible Q e f o o :=
  fun _ z _ _ _ _ _ _ => z

theorem cb_one : cb_constructible Q e f o e :=
  fun _ _ u _ _ _ _ _ => u

theorem cb_add (ha : cb_constructible Q e f o a) (hb : cb_constructible Q e f o b)
    (k : Plus Q e f a b c) : cb_constructible Q e f o c :=
  fun U z u d n m i r => d (ha U z u d n m i r) (hb U z u d n m i r) k

theorem cb_neg (ha : cb_constructible Q e f o a) (k : Plus Q e f a b o) :
    cb_constructible Q e f o b :=
  fun U z u d n m i r => n (ha U z u d n m i r) k

theorem cb_mul (ha : cb_constructible Q e f o a) (hb : cb_constructible Q e f o b)
    (k : Times Q e f a b c) : cb_constructible Q e f o c :=
  fun U z u d n m i r => m (ha U z u d n m i r) (hb U z u d n m i r) k

theorem cb_inv (ha : cb_constructible Q e f o a) (k : Times Q e f a b e) :
    cb_constructible Q e f o b :=
  fun U z u d n m i r => i (ha U z u d n m i r) k

theorem cb_root (ha : cb_constructible Q e f o a) (sb : SquareValue Q e f b)
    (k : Times Q e f b b a) : cb_constructible Q e f o b :=
  fun U z u d n m i r => r (ha U z u d n m i r) sb k

/-- A comparison on the fixed line preserves the cone. The full return
    law provides a root of a norm and the root is itself fixed. -/
theorem cb_positive (h : rf_law Q e o) (s : Start Q e f o)
    (m : cx_fixed Q e f R E F T) (xa : T x I) (sx : SquareValue Q e f x) :
    SquareValue R E F I := by
  have p := s.1.spine
  obtain ⟨b,bb⟩ := (ev_square_iff p (cx_ab s)).mp (rf_forward h).2 x (m.1 xa).1.1
  obtain ⟨j,bj⟩ := m.2.1 b (sy_fixed p (cx_ab s) sx bb)
  exact ⟨j,j,(m.1 bj).2,(m.2.2.2.2 bj bj xa).mp bb⟩

theorem cb_positive_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xa : T x I) :
    SquareValue Q e f x ↔ SquareValue R E F I :=
  ⟨cb_positive h s m xa, cb_positive k t (cx_reverse m) xa⟩

/-- On the self-adjoint line every element has a sign. This uses the
    full square-root consequence of return, without an order premise. -/
theorem cb_sign (h : rf_law Q e o) (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    SquareValue Q e f x ∨ ∃ b, Plus Q e f x b o ∧ SquareValue Q e f b := by
  have p := s.1.spine
  obtain ⟨y,yy⟩ := (ev_square_iff p (cx_ab s)).mp (rf_forward h).2 x ax.1
  exact script_sign_fixed_root p (cx_ab s) yy ax

theorem cb_comparison (h : rf_law Q e o) (s : Start Q e f o) :
    NormComparison Q e f :=
  (positive_coverage_signs s.1.spine).mpr (fun _ => cb_sign h s)

/-- Any fixed root is constructible from its square. For a negative
    root, first construct its opposite and then reverse the sign. -/
theorem cb_real_root (h : rf_law Q e o) (s : Start Q e f o)
    (ha : cb_constructible Q e f o a) (fb : Adjoint Q e f b b)
    (bb : Times Q e f b b a) : cb_constructible Q e f o b := by
  have p := s.1.spine
  rcases cb_sign h s fb with sb | ⟨c,neg,sc⟩
  · exact cb_root ha sb bb
  exact cb_neg (cb_root ha sc (cx_negative_mul p neg neg bb))
    ((Seed.moves p.incidence p.moves).commute p.origin neg)

/-- A comparison transports the order of fixed elements. -/
theorem cb_order (h : rf_law Q e o) (s : Start Q e f o)
    (m : cx_fixed Q e f R E F T) (xi : T x I) (yj : T y J) (le : NormBelow Q e f x y) :
    NormBelow R E F I J := by
  obtain ⟨d,sd,add⟩ := le
  obtain ⟨k,dk⟩ := m.2.1 d (norm_square_fixed s.1.spine sd)
  exact ⟨k,cb_positive h s m dk sd,(m.2.2.2.1 xi dk yj).mp add⟩

theorem cb_order_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xi : T x I) (yj : T y J) :
    NormBelow Q e f x y ↔ NormBelow R E F I J :=
  ⟨cb_order h s m xi yj,cb_order k t (cx_reverse m) xi yj⟩

/-- Constructibility implies self-adjointness before any comparison is supplied. -/
theorem cb_real (s : Start Q e f o) (hx : cb_constructible Q e f o x) :
    Adjoint Q e f x x := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  refine hx (fun y => Adjoint Q e f y y) (adjoint_zero p) (adjoint_unit p)
    (fun ha hb k => ha.add p hb k k) (fun ha k => cx_negative_fixed p ha k)
    (fun ha hb k => ha.product p hb k (ab k)) ?_ (fun _ sb _ => norm_square_fixed p sb)
  intro a b ha k
  exact nr_fixed_div p ab ha (adjoint_unit p)
    (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr k) p.unit).1 k

/-- Both comparisons carry every construction to the same construction.
    No generation hypothesis about the ambient fixed line is used. -/
theorem cb_shared (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (n : cx_fixed Q e f R E F S)
    (hx : cb_constructible Q e f o x) :
    ∃ y, T x y ∧ S x y ∧ cb_constructible R E F O y := by
  have p := s.1.spine
  have q := t.1.spine
  have ab : Abelian Q e f := cx_ab s
  have cd : Abelian R E F := cx_ab t
  obtain ⟨me,mz⟩ := cx_fixed_unit p q m
  obtain ⟨ne,nz⟩ := cx_fixed_unit p q n
  refine hx (fun x => ∃ y, T x y ∧ S x y ∧ cb_constructible R E F O y)
    ⟨O,mz,nz,cb_zero⟩ ⟨E,me,ne,cb_one⟩ ?_ ?_ ?_ ?_ ?_
  · rintro a b c ⟨i,mi,ni,ci⟩ ⟨j,mj,nj,cj⟩ k
    have pc := (m.1 mi).1.add p (m.1 mj).1 k k
    obtain ⟨u,mu⟩ := m.2.1 c pc
    obtain ⟨v,nv⟩ := n.2.1 c pc
    have l := (m.2.2.2.1 mi mj mu).mp k
    have r := (n.2.2.2.1 ni nj nv).mp k
    exact ⟨u,mu,(q.incidence.single q.moves r l) ▸ nv,cb_add ci cj l⟩
  · rintro a b ⟨i,mi,ni,ci⟩ k
    have pb := cx_negative_fixed p (m.1 mi).1 k
    obtain ⟨u,mu⟩ := m.2.1 b pb
    obtain ⟨v,nv⟩ := n.2.1 b pb
    have l := (m.2.2.2.1 mi mu mz).mp k
    have r := (n.2.2.2.1 ni nv nz).mp k
    exact ⟨u,mu,((Seed.moves q.incidence q.moves).cancel q.origin r l) ▸ nv,cb_neg ci l⟩
  · rintro a b c ⟨i,mi,ni,ci⟩ ⟨j,mj,nj,cj⟩ k
    have pc := (m.1 mi).1.product p (m.1 mj).1 k (ab k)
    obtain ⟨u,mu⟩ := m.2.1 c pc
    obtain ⟨v,nv⟩ := n.2.1 c pc
    have l := (m.2.2.2.2 mi mj mu).mp k
    have r := (n.2.2.2.2 ni nj nv).mp k
    exact ⟨u,mu,(q.incidence.rays.single r l) ▸ nv,cb_mul ci cj l⟩
  · rintro a b ⟨i,mi,ni,ci⟩ k
    have na := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr k) p.unit).1
    have pb := nr_fixed_div p ab (m.1 mi).1 (adjoint_unit p) na k
    obtain ⟨u,mu⟩ := m.2.1 b pb
    obtain ⟨v,nv⟩ := n.2.1 b pb
    have l := (m.2.2.2.2 mi mu me).mp k
    have r := (n.2.2.2.2 ni nv ne).mp k
    have ii := (live_factors q ((q.incidence.projective_times q.moves _ _ _).mpr l) q.unit).1
    exact ⟨u,mu,(q.cancel_right ii (cd r) (cd l)) ▸ nv,cb_inv ci l⟩
  · rintro a b ⟨i,mi,ni,ci⟩ sb k
    have pb := norm_square_fixed p sb
    obtain ⟨u,mu⟩ := m.2.1 b pb
    obtain ⟨v,nv⟩ := n.2.1 b pb
    have l := (m.2.2.2.2 mu mu mi).mp k
    have r := (n.2.2.2.2 nv nv ni).mp k
    have su := cb_positive h s m mu sb
    have sv := cb_positive h s n nv sb
    exact ⟨u,mu,(ordered_heat_root_unique q cd sv su r l) ▸ nv,cb_root ci su l⟩

theorem cb_agreement (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (n : cx_fixed Q e f R E F S)
    (hx : cb_constructible Q e f o x) (xi : T x I) (xj : S x J) : I=J := by
  obtain ⟨y,my,ny,_⟩ := cb_shared h s t m n hx
  exact (cx_fixed_single s.1.spine t.1.spine m xi my).trans
    (cx_fixed_single s.1.spine t.1.spine n ny xj)

theorem cb_agreement_iff (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (n : cx_fixed Q e f R E F S)
    (hx : cb_constructible Q e f o x) : T x I ↔ S x I := by
  obtain ⟨y,my,ny,_⟩ := cb_shared h s t m n hx
  exact ⟨fun mi => (cx_fixed_single s.1.spine t.1.spine m my mi) ▸ ny,
    fun ni => (cx_fixed_single s.1.spine t.1.spine n ny ni) ▸ my⟩

theorem cb_transport (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xi : T x I) (hx : cb_constructible Q e f o x) :
    cb_constructible R E F O I := by
  obtain ⟨y,my,_,hy⟩ := cb_shared h s t m m hx
  exact (cx_fixed_single s.1.spine t.1.spine m my xi) ▸ hy

theorem cb_transport_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (xi : T x I) :
    cb_constructible Q e f o x ↔ cb_constructible R E F O I :=
  ⟨cb_transport h s t m xi, cb_transport k t s (cx_reverse m) xi⟩

#print axioms cb_constructible
#print axioms cb_zero
#print axioms cb_one
#print axioms cb_add
#print axioms cb_neg
#print axioms cb_mul
#print axioms cb_inv
#print axioms cb_root
#print axioms cb_positive
#print axioms cb_positive_iff
#print axioms cb_sign
#print axioms cb_comparison
#print axioms cb_real_root
#print axioms cb_order
#print axioms cb_order_iff
#print axioms cb_real
#print axioms cb_shared
#print axioms cb_agreement
#print axioms cb_agreement_iff
#print axioms cb_transport
#print axioms cb_transport_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
