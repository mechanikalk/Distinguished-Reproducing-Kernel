import BinaryReturnProducts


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

/-- The computed table can record its input law, its equivalence
    with existence of a solution and the rule for reading back at
    all finite depths. Reading any such record needs a proof. -/
theorem br_record (n : Nat) :
    br_datum Q ↔ ∃ e f o,
      let A := br_table Q e f o
      let R := fold_record A n
      R (br_law Q e f o) ∧ R (rl_round Q e o) ∧ R (br_datum Q) ∧
      R (br_datum Q ↔ ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ cl_datum K) ∧
      R (cl_datum A) ∧
      R (Agree A (Dual Q e true) ∧ Agree (ReadQ A) (Projective.quadrance Q e true) ∧
        Agree (ReadS A) (Projective.spread Q e true)) ∧
      R (∃ D, ProbeSymmetry Q D ∧ Transport A D ∧ ¬ Corresponds D A A) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record A m P ↔ P) := by
  constructor
  · rintro ⟨e,f,o,h,rep⟩
    have one := br_once_of h rep
    obtain ⟨_,_,r⟩ := br_single h one
    have put := fold_write r n
    have d := br_solution h rep
    exact ⟨e,f,o,put _ h,put _ rep,put _ ⟨e,f,o,h,rep⟩,put _ br_iff,
      put _ d,put _ (br_measure h one),put _ (br_not_fixed h.1 d),(fold_rules r n).1⟩
  rintro ⟨e,f,o,u,v,_⟩
  exact ⟨e,f,o,fold_read n _ u,fold_read n _ v⟩

/-- No field, point, relation, cardinality or existence premise.
    The same graph supports two coherent but distinct exact tables. -/
theorem br_exists :
    ∃ (X : Type) (Q : X → X → Prop), br_datum Q ∧
    ∃ e f o a b,
      let A := br_table Q e f o
      let B := br_table Q a b o
      Q a e ∧ a≠e ∧ Equivalent Q (Links A) ∧ Equivalent Q (Links B) ∧
      cl_datum A ∧ cl_datum B ∧ ¬ Agree A B ∧
      (∀ D, Transport A D ↔ Transport B D) ∧
      (∃ D, ProbeSymmetry Q D ∧ CoherentMove D Q Q e a A B) ∧
      (∀ n : Nat, fold_record A n (br_datum Q)) ∧
      ∃ i t d, ReturnsAt A e i o ∧ Plus (Links A) e i e e t ∧ A e e d ∧
        ∀ n : Nat, Power (Links A) e i t n d ↔ n=3 := by
  obtain ⟨X,K,d,_⟩ := cl_exists
  have q : br_datum (Links K) := br_iff.mpr ⟨K,fun _ _ => Iff.rfl,d⟩
  obtain ⟨e,f,o,h,rep⟩ := id q
  have one := br_once_of h rep
  obtain ⟨a,b,_,_,ae,ne,k,two,_,diff,acts,_,D,m,_,coh⟩ := br_opposite h rep
  obtain ⟨i,t,z,_,r,sum,cell,degree⟩ := bn_nat_degree h one
  exact ⟨X,Links K,q,e,f,o,a,b,ae,ne,h.1,k.1,br_solution h rep,br_solution k two,
    diff,acts,⟨D,(br_symmetry h one D).mp m,coh⟩,fun n => fold_write r n _ q,
    i,t,z,r,sum,cell,degree⟩

#print axioms br_record
#print axioms br_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
