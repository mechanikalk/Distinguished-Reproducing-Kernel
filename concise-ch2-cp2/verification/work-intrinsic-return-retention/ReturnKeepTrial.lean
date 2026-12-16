import ReturnKeepSeed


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

/-- The two clauses of the seed are preserved by incidence and the
    empty-row test. The latter identifies the origin in the chart. -/
theorem kp_cell (p : Spine Q e f o) (hit : Q x y ↔ Q u v)
    (zero : Origin Q x ↔ Origin Q u) (z : X) :
    kp_seed Q e o x y z ↔ kp_seed Q e o u v z := by
  have pin (w : X) : Origin Q w ↔ w=o := ⟨p.pin,fun eq => eq.symm ▸ p.origin⟩
  exact or_congr (and_congr hit Iff.rfl)
    (and_congr ((pin x).symm.trans (zero.trans (pin u))) Iff.rfl)

theorem kp_link (p : Spine Q e f o) (m : sc_pair Q M N) :
    LinkedPair (kp_seed Q e o) M N := by
  have n := sc_swap (fun _ _ => p.symmetric) m
  have eq := kp_seed_links p
  exact ⟨sc_line eq m.1,sc_line eq m.2.1,fun a b z =>
    ⟨kp_cell p (m.2.2 a b) (sc_origin m a) z,kp_cell p (n.2.2 b a) (sc_origin n b) z⟩⟩

/-- The reconstructed compact comparison supplies the required motions.
    On the sparse table they still preserve every occupied label. -/
theorem kp_trial (st : Start Q e f o) : Trial (kp_seed Q e o) e f o := by
  have p := (start_iff.mp st).realizes.spine
  have g := kp_seed_links p
  obtain ⟨r,s,_⟩ := sx_dual st
  have eq : Equivalent (Links (kp_seed Q e o)) (Links (Dual Q e true)) :=
    fun x y => (g x y).symm.trans (s x y)
  have keep {D : X → X → Prop} (m : Transport (Dual Q e true) D) :
      Transport (kp_seed Q e o) D := by
    have br := Transport.links m
    refine ⟨m.1,m.2.1,?_⟩
    intro x y u v xu yv
    exact kp_cell p ((s _ _).trans ((br.edge xu yv).trans (s _ _).symm))
      ((s.origin _).trans ((br.origin xu).trans (s.origin _).symm))
  refine ⟨(kp_seed_row p).mpr ⟨rfl,rfl⟩,(g.origin _).mp p.origin,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    rcases r.1.2.2.1.1 x ((aligned_change eq e x).mp hx) with same|⟨M,N,m,k⟩
    · exact .inl same
    exact .inr ⟨M,N,kp_link p (sc_pair_of s m),k⟩
  · intro x y a b
    have rx := (p.aligned_axis x).mp ((aligned_change g _ _).mpr a.aligned)
    have ry := (p.aligned_axis y).mp ((aligned_change g _ _).mpr b.aligned)
    have nx : ¬ Origin Q x := fun z =>
      a.live (fun h => p.unit ((g.origin e).mpr h)) ((g.origin x).mp z)
    exact (g.radial x y).mp ((p.pencil rx nx y).mpr ry)
  · intro x
    obtain ⟨y,⟨D,d,xy⟩,ay⟩ := r.1.2.2.2.1 x
    exact ⟨y,⟨D,keep d,xy⟩,(aligned_change eq _ _).mpr ay⟩
  obtain ⟨D,d,ef,fe,fix⟩ := total_exchange r.datum
  refine ⟨D,keep d,ef,fe,?_⟩
  intro k j x y nk kj row part xy
  exact (eq.row _ _).mpr (fix k j x y (fun h => nk ((eq.origin k).mpr h)) kj
    ((eq.row _ _).mp row) ((aligned_change eq _ _).mp part.aligned) xy)

#print axioms kp_cell
#print axioms kp_link
#print axioms kp_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
