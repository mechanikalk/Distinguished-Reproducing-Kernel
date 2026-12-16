import ReturnProjectivityFixed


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

/-- The upper bound alone suffices over the ambient tests. This
    applies the degree check to every productive reply, with the
    two powers varied independently. -/
theorem pj_degree (base : pj_base Q e o) (bound : pj_bound Q)
    (rep : FullReply (kp_seed Q e o) K) :
    ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
      IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
      K x x d ∧ sh_table K a x z ∧ Projective.times Q e d z e ∧
      ∀ m n : Nat, (Projective.power Q e t m d ∧
        ∃ u, Projective.power Q e t n u ∧ Projective.times Q e u z e) ↔
        (m=3 ∧ n=3) := by
  obtain ⟨_,cell⟩ := pj_cell.mp ⟨base,bound⟩
  have g := (fj_answers cell).2.1
  obtain ⟨k,w,_⟩ := kp_every_accepted g rep
  obtain ⟨_,r⟩ := fj_witness k w
  obtain ⟨x,a,t,d,z,ix,ia,nx,sum,form,pos,neg,mul,test⟩ := kc_ball (sh_derive r).1
  have eq := kp_seen k
  have p := r.spine
  have prod (u) := (eq.times e u z e).trans (p.incidence.projective_times p.moves u z e)
  have changePower (n : Nat) (u : X) :
      Projective.power Q e t n u ↔ Projective.power (Links K) e t n u := by
    induction n generalizing u with
    | zero => exact and_congr (eq.radial e t) Iff.rfl
    | succ n ih =>
      exact exists_congr fun v => and_congr (ih v) (eq.times e v t u)
  have pow (n u) := (changePower n u).trans (uf_degree_power p t n u)
  have bridge : Bridge Q (Links K) Eq :=
    ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,by rintro x y _ _ rfl rfl; exact eq x y⟩
  have interior (u : X) := dc_interior_map bridge base.1.1 (Eq.refl u)
  refine ⟨x,a,t,d,z,?_,?_,nx,?_,(eq.form e true x x t).mpr form,pos,neg,(prod d).mpr mul,?_⟩
  · exact (interior x).mpr ix
  · exact (interior a).mpr ia
  · exact (eq.sum x a o).mpr sum
  intro m n
  exact (and_congr (pow m d) (exists_congr fun u => and_congr (pow n u) (prod u))).trans (test m n)

#print axioms pj_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
