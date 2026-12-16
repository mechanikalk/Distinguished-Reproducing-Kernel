import SymmetryTrackHidden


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

/-- Close any one live residual point with the silent point under
    paired motions. Every point outside this closure must give a hit. -/
def sx_fill (Q : X → X → Prop) (e o : X) :=
  ∀ S : X → Prop, S o → (∃ x, sx_quiet Q e x ∧ ¬ Origin Q x ∧ S x) →
    (∀ M N, rl_pair Q M N → ∀ x y, S x → M x y → S y) →
    ∀ y, (∃ t, Radial Q e t ∧ Q y t) ∨ S y

/-- The displacement and its normalization refer to just the first
    mark and the silent point. All live residual rows keep their readings. -/
def sx_step (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ M o e ∧ Q a e ∧
    ∀ k, sx_quiet Q e k → ¬ Origin Q k → ∀ x y, M x y → Same Q k x y

theorem sx_residual (p : Spine Q e f o) (h : sx_quiet Q e x) : Aligned Q f x :=
  (p.vertical _).mp fun t rt => ⟨fun k => (p.origin _ k).elim,fun k => (h t rt k).elim⟩

theorem sx_fibre (r : ReturnsAt K e f o) (s : Equivalent Q (Links K))
    (h : sx_quiet Q e x) (nx : ¬ Origin Q x) : Partner K f x := by
  have p := spine_under s.reverse r.spine
  have al := (aligned_change s f x).mp (sx_residual p h)
  exact ((total_orbit r.datum r.spine.upright).mp al).resolve_left
    (fun eq => nx (eq.symm ▸ p.origin))

theorem sx_fill_of (st : Start Q e f o) : sx_fill Q e o := by
  obtain ⟨r,s⟩ := sn_build st
  intro S so seed step y
  obtain ⟨x,sil,nx,hx⟩ := seed
  rcases sx_reach_of st y with hit|al
  · exact .inl hit
  right
  rcases (total_orbit r.datum r.spine.upright).mp ((aligned_change s f y).mp al) with eq|py
  · exact eq.symm ▸ so
  obtain ⟨M,N,m,xy⟩ := pair_then (pair_back (sx_fibre r s sil nx)) py
  exact step M N (bn_move_pair s.reverse (rl_old r m)) x y hx xy

theorem sx_step_of (st : Start Q e f o) : sx_step Q e o := by
  obtain ⟨r,s⟩ := sn_build st
  obtain ⟨_,_,_,⟨M,m,oe,all⟩,_⟩ := sn_start st
  obtain ⟨a,ao⟩ := m.onto o
  refine ⟨M,a,m.toParallel,ao,oe,all _ ao,?_⟩
  intro k sil nk x y xy
  have pk := sx_fibre r s sil nk
  exact (s.same _ _ _).mpr ((cm_partner_same pk x y).mpr ((s.same _ _ _).mp (m.along xy)))

theorem sx_pencil (h : sx_fill Q e o) (free : sx_quiet Q e f) (live : ¬ Origin Q f)
    (ho : Origin Q o) : sx_reach Q e f :=
  h (Aligned Q f) ⟨_,zero_axis ho,fun _ => Iff.rfl⟩
    ⟨f,free,live,_,.inl rfl,fun _ => Iff.rfl⟩
    (fun _ _ m _ _ al v => (m.1.2.2 v f).mp al)

#print axioms sx_fill
#print axioms sx_step
#print axioms sx_residual
#print axioms sx_fibre
#print axioms sx_fill_of
#print axioms sx_step_of
#print axioms sx_pencil
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
