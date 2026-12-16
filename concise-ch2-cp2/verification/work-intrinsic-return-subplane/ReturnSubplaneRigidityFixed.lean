import ReturnSubplaneZero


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

/-- A norm witness goes forward along the comparison. Its two factors
    have images because they belong to the source axis. -/
theorem gp_rigid_positive (m : gp_axis Q e f R E F T)
    (i : T x x') (sq : SquareValue Q e f x) : SquareValue R E F x' := by
  obtain ⟨a,b,star,mul⟩ := sq
  obtain ⟨u,l⟩ := gp_total m star.radial
  obtain ⟨v,r⟩ := gp_total m star.1
  exact ⟨u,v,(gp_star m l r).mp star,(gp_mul m l r i).mp mul⟩

/-- Equal values on the two marks propagate through every construction.
    In the root step, preservation of norm witnesses forces the same sign. -/
theorem gp_rigid_common (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W)
    (hx : cb_constructible Q e f o x) : ∃ y, T x y ∧ W x y := by
  have p := s.1.spine
  have q := t.1.spine
  have ab : Abelian R E F := cx_ab t
  have mz := gp_zero s t m
  have nz := gp_zero s t n
  refine hx (fun x => ∃ y, T x y ∧ W x y) ⟨O,mz,nz⟩ ⟨E,gp_one m,gp_one n⟩ ?_ ?_ ?_ ?_ ?_
  · rintro a b c ⟨i,mi,ni⟩ ⟨j,mj,nj⟩ k
    obtain ⟨u,mu⟩ := gp_total m k.1
    obtain ⟨v,nv⟩ := gp_total n k.1
    have l := (gp_add m mi mj mu).mp k
    have r := (gp_add n ni nj nv).mp k
    exact ⟨u,mu,(q.incidence.single q.moves r l) ▸ nv⟩
  · rintro a b ⟨i,mi,ni⟩ k
    have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr k).2.1
    obtain ⟨u,mu⟩ := gp_total m rb
    obtain ⟨v,nv⟩ := gp_total n rb
    have l := (gp_add m mi mu mz).mp k
    have r := (gp_add n ni nv nz).mp k
    exact ⟨u,mu,((Seed.moves q.incidence q.moves).cancel q.origin r l) ▸ nv⟩
  · rintro a b c ⟨i,mi,ni⟩ ⟨j,mj,nj⟩ k
    obtain ⟨u,mu⟩ := gp_total m (product_axis k)
    obtain ⟨v,nv⟩ := gp_total n (product_axis k)
    have l := (gp_mul m mi mj mu).mp k
    have r := (gp_mul n ni nj nv).mp k
    exact ⟨u,mu,(q.incidence.rays.single r l) ▸ nv⟩
  · rintro a b ⟨i,mi,ni⟩ k
    obtain ⟨u,mu⟩ := gp_total m (product_axes k).2
    obtain ⟨v,nv⟩ := gp_total n (product_axes k).2
    have l := (gp_mul m mi mu (gp_one m)).mp k
    have r := (gp_mul n ni nv (gp_one n)).mp k
    have live := (live_factors q ((q.incidence.projective_times q.moves _ _ _).mpr l) q.unit).1
    exact ⟨u,mu,(PencilMoves.cancel_factor q.incidence.rays live r l) ▸ nv⟩
  · rintro a b ⟨i,mi,ni⟩ sb k
    obtain ⟨u,mu⟩ := gp_total m (product_axes k).1
    obtain ⟨v,nv⟩ := gp_total n (product_axes k).1
    have l := (gp_mul m mu mu mi).mp k
    have r := (gp_mul n nv nv ni).mp k
    exact ⟨u,mu,(ordered_heat_root_unique q ab (gp_rigid_positive n nv sb)
      (gp_rigid_positive m mu sb) r l) ▸ nv⟩

/-- Exhaustiveness is needed on the source alone. -/
theorem gp_rigid_fixed (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W)
    (ax : Adjoint Q e f x x) (y : Y) : T x y ↔ W x y := by
  obtain ⟨_,mu,nu⟩ := gp_rigid_common s t m n (g x ax)
  exact ⟨fun i => gp_single m mu i ▸ nu,fun i => gp_single n nu i ▸ mu⟩

/-- Write x = a + ib. Both fixed coefficients have the same images, so a
    common choice for i determines every image, including off the fixed line. -/
theorem gp_rigid_phase (s : Start Q e f o) (t : Start R E F O)
    (g : ge_exhaustive Q e f o)
    (m : gp_axis Q e f R E F T) (n : gp_axis Q e f R E F W)
    (ph : AxialPhase Q e f o i) (mi : T i I) (ni : W i I)
    (x : X) (y : Y) : T x y ↔ W x y := by
  have q := t.1.spine
  have same (rx : Radial Q e x) : ∃ z, T x z ∧ W x z := by
    obtain ⟨a,b,l⟩ := cartesian_exists s.1.spine (cx_ab s) ph rx
    obtain ⟨u,ma,na⟩ := gp_rigid_common s t m n (g a l.realPart)
    obtain ⟨v,mb,nb⟩ := gp_rigid_common s t m n (g b l.imagPart)
    obtain ⟨w,ib,add⟩ := l.value
    obtain ⟨_,mw⟩ := gp_total m (product_axis ib)
    obtain ⟨_,nw⟩ := gp_total n (product_axis ib)
    obtain rfl := q.incidence.rays.single ((gp_mul m mi mb mw).mp ib) ((gp_mul n ni nb nw).mp ib)
    obtain ⟨z,mx⟩ := gp_total m rx
    obtain ⟨_,nx⟩ := gp_total n rx
    have eq := q.incidence.single q.moves ((gp_add n na nw nx).mp add) ((gp_add m ma mw mx).mp add)
    exact ⟨z,mx,eq ▸ nx⟩
  constructor
  · intro xy
    obtain ⟨_,mu,nu⟩ := same (gp_left m xy)
    exact gp_single m mu xy ▸ nu
  intro xy
  obtain ⟨_,mu,nu⟩ := same (gp_left n xy)
  exact gp_single n nu xy ▸ mu

#print axioms gp_rigid_positive
#print axioms gp_rigid_common
#print axioms gp_rigid_fixed
#print axioms gp_rigid_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
