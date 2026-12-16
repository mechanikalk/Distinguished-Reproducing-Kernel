import SymmetryTrackExamples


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

theorem sx_symmetry (st : Start Q e f o) (D : X → X → Prop) :
    Transport (Dual Q e true) D ↔ ProbeSymmetry Q D := by
  obtain ⟨r,s,_⟩ := sx_dual st
  apply (r.coupled_iff D).symm.trans
  constructor
  · intro c
    apply bn_move_symmetry s.reverse
    exact ⟨c.1,c.2.1,fun a b => rl_all_read r (c.2.2 a b)⟩
  exact fun m => (bn_move_symmetry s m).coupled

/-- One fixed measurement unit per table coexists with distinct
    tables on the graph, even after exact repetition is required. -/
theorem sx_opposite (st : Start Q e f o) (rep : rl_round Q e o) :
    let A := Dual Q e true
    ∃ a b,
      let B := Dual Q a true
      IntrinsicSum Q a e o ∧ Q a e ∧ a≠e ∧ Start Q a b o ∧ rl_round Q a o ∧
      cl_datum B ∧ ¬ Agree A B ∧
      (∀ D, Transport A D ↔ Transport B D) ∧
      ∃ D, ProbeSymmetry Q D ∧ CoherentMove D Q Q e a A B := by
  obtain ⟨r,s,_⟩ := sx_dual st
  obtain ⟨a,b,_,sum,ae,ne,h,rep',_,_,_,_,D,tr,da,_⟩ := br_opposite (br_law_of r s) rep
  obtain ⟨j,t⟩ := br_plain.mp ⟨b,h,br_once_of h rep'⟩
  have m := (br_symmetry (br_law_of r s) (br_once_of (br_law_of r s) rep) D).mp tr
  have u := sx_table st
  have v := sx_table t
  exact ⟨a,j,sum,ae,ne,t,rep',sx_solution t rep',fun k => ne ((u.unit v).mp k).symm,
    fun d => (sx_symmetry st d).trans (sx_symmetry t d).symm,
    D,m,(coherent_iff u v).mpr ((state_iff u v).mpr ⟨probe_bridge m,da⟩)⟩

/-- At every finite depth the computed table records its hypotheses,
    the general recovery rule, and the rule for decoding such records. -/
theorem sx_record (n : Nat) :
    sx_datum Q ↔ ∃ e o,
      let A := Dual Q e true
      let R := fold_record A n
      R (sx_env Q e o) ∧ R (sx_return Q e) ∧ R (rl_round Q e o) ∧
      R (sx_datum Q) ∧
      R (sx_datum Q ↔ ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ cl_datum K) ∧
      R (sx_env Q e o ∧ sx_return Q e ∧ rl_once Q e o ↔ ∃ i, Start Q e i o) ∧
      R (∀ x z, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z)) ∧
      R (cl_datum A) ∧
      R (Agree (ReadQ A) (Projective.quadrance Q e true) ∧
        Agree (ReadS A) (Projective.spread Q e true)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record A m P ↔ P) := by
  constructor
  · rintro ⟨e,o,h,r,rep⟩
    have one := sx_single h rep
    obtain ⟨i,st⟩ := sx_recover h one r
    obtain ⟨ret,_,measure⟩ := sx_dual st
    have put := fold_write ret n
    exact ⟨e,o,put _ h,put _ r,put _ rep,put _ ⟨e,o,h,r,rep⟩,put _ sx_iff,
      put _ sx_one_step,put _ ((sx_period h one).mp r),put _ (sx_solution st rep),
      put _ measure,(fold_rules ret n).1⟩
  rintro ⟨e,o,u,v,w,_⟩
  exact ⟨e,o,fold_read n _ u,fold_read n _ v,fold_read n _ w⟩

/-- A closed existence result. No field or incidence graph is
    supplied to the theorem. -/
theorem sx_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e f o : X),
      let A := Dual Q e true
      sx_datum Q ∧ sx_env Q e o ∧ sx_return Q e ∧ rl_round Q e o ∧
      Start Q e f o ∧ Equivalent Q (Links A) ∧ cl_datum A ∧
      (∀ x z, ¬ Origin Q x → (sx_next Q (sx_quiet Q x) z ↔ Aligned Q x z)) ∧
      (∀ n : Nat, fold_record A n (sx_datum Q)) ∧
      ∃ a, a≠e ∧ cl_datum (Dual Q a true) ∧ ¬ Agree A (Dual Q a true) ∧
        ∀ D, Transport A D ↔ Transport (Dual Q a true) D := by
  obtain ⟨X,Q,d,_⟩ := br_exists
  have q := sx_binary.mpr d
  obtain ⟨e,o,h,r,rep⟩ := id q
  have one := sx_single h rep
  obtain ⟨f,st⟩ := sx_recover h one r
  obtain ⟨a,_,_,_,ne,_,_,sol,diff,act,_⟩ := sx_opposite st rep
  exact ⟨X,Q,e,f,o,q,h,r,rep,st,(sx_dual st).2.1,sx_solution st rep,
    (sx_period h one).mp r,fun n => fold_write (sx_dual st).1 n _ q,a,ne,sol,diff,act⟩

#print axioms sx_symmetry
#print axioms sx_opposite
#print axioms sx_record
#print axioms sx_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
