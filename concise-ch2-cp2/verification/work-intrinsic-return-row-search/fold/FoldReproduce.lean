import FoldRecorded
import FoldSparse
import SignedExactTableSlice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- The same pair of returned answers recovers all four readings
    for every old pair. Even when only one old answer is blank,
    the comparisons are exactly reproduced on both tables. -/
theorem hs_echo_every (whole : WholeComparison K) :
    Concise.ContactInput.datum (Links K) ↔
    ∀ a b c d x y, K a b x → K c d y →
      ∃ i j u v, K i j u ∧ K j i v ∧
        (∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z) ∧
          (hs_dual K x y z ↔ hs_dual K u v z) ∧ (hs_dual K y x z ↔ hs_dual K v u z)) ∧
        ((∃ M N, LinkedPair K M N ∧ M x u ∧ N y v) ↔
          (Origin (Links K) x ↔ Origin (Links K) y)) := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  constructor
  · intro datum a b c d x y ab cd
    have full := hs_echo_full r ((hs_echo_criterion r).mp datum)
    obtain ⟨i,u,v,ie,ei,same⟩ := cl_all r (cl_history r full) ab cd
    exact ⟨i,e,u,v,ie,ei,hs_path_witness r ((hs_path_full r).mpr full)
      ((hs_path_exact r).mpr same),
      hs_echo_reverse r (lg_radial r.2 ab) (lg_radial r.2 cd) ie ei same⟩
  intro read
  apply (hs_echo_all whole).mpr
  intro a b c d x y ab cd flags
  obtain ⟨i,j,u,v,ij,ji,_,symmetry⟩ := read a b c d x y ab cd
  obtain ⟨M,N,p⟩ := symmetry.mpr flags
  exact ⟨i,j,u,v,M,N,ij,ji,p⟩

/-- Replace the reflected diagonal and column test by one unmarked
    comparison of emitted pairs under the table's own symmetries. -/
theorem hs_echo_datum :
    Concise.ContactInput.datum Q ↔
      ∃ (Y : Type) (U : Y → Y → Y → Prop) (F : X → Y → Prop) (e : X) (E : Y),
        WholeComparison U ∧
        (∀ a b c d x y, U a b x → U c d y →
          (Origin (Links U) x ↔ Origin (Links U) y) →
            ∃ i j u v M N, U i j u ∧ U j i v ∧ LinkedPair U M N ∧ M x u ∧ N y v) ∧
        (∃ a, ∀ t, U a t E) ∧ F e E ∧
        (Bridge Q (Links U) F ∨ Bridge Q (Links (hs_dual U)) F) ∧
        ∀ x y a, Radial Q e x → F x a → F y a → y=x := by
  apply hs_exact_one_table.trans
  constructor
  · rintro ⟨Y,U,F,a,b,whole,point,rest⟩
    exact ⟨Y,U,F,a,b,whole,(hs_echo_all whole).mp
      ((hs_exact_admission_point whole).mpr point),rest⟩
  rintro ⟨Y,U,F,a,b,whole,copy,rest⟩
  exact ⟨Y,U,F,a,b,whole,(hs_exact_admission_point whole).mp
    ((hs_echo_all whole).mpr copy),rest⟩

/-- On one actual pair, the exact symmetry test at only the
    reference column returns the solution, the two-cell readings,
    all finite stores, and the rule for reading their proof back. -/
theorem hs_echo_record (r : ReturnsAt K e f o) :
    (∀ x d, K x e d → d≠o →
      ∃ i j u v M N, K i j u ∧ K j i v ∧ LinkedPair K M N ∧ M d u ∧ N e v) ↔
      pure_record K (pure_record (hs_dual K) (
        Concise.ContactInput.datum (Links K) ∧ rax_solution (Links K) e K (hs_dual K) ∧
        (SaturatedRead K e f (JointRead K e f o) o e e ∧
          ¬ SaturatedRead K e f (JointRead K e f o) e e e) ∧
        (¬ Aligned (Links K) e f ∧ sx_quiet (Links K) f e) ∧
        (∀ a b c d x y, K a b x → K c d y →
          ∃ i j u v, K i j u ∧ K j i v ∧
            (∀ z, (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z) ∧
              (hs_dual K x y z ↔ hs_dual K u v z) ∧ (hs_dual K y x z ↔ hs_dual K v u z)) ∧
            ((∃ M N, LinkedPair K M N ∧ M x u ∧ N y v) ↔
              (Origin (Links K) x ↔ Origin (Links K) y))) ∧
        (∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T) ∧
        ∀ Z T, pure_chain K (hs_dual K) Z T →
          (VerifiedBit K T ↔ Z) ∧ (VerifiedBit (hs_dual K) T ↔ Z))) := by
  constructor
  · intro copy
    have input := (hs_echo_criterion r).mpr copy
    have sol := (hs_exact_admission r).mp input
    exact (au_both (rax_solution_iff.mp sol)).mpr
      ⟨input,sol,hs_echo_contrast r,hs_echo_direction r,
       (hs_echo_every (datum_full r.datum)).mp input,
       (hs_path_growth r).mp ((hs_path_pair r).mpr sol),hs_exact_readback sol⟩
  intro proof
  exact (hs_echo_criterion r).mp (pure_record_read (pure_record_read proof)).1

/-- A closed instance. Neither a table nor a history is given. -/
theorem hs_echo_model :
    ∃ (Y : Type) (U : Y → Y → Y → Prop) (e f o : Y),
      ReturnsAt U e f o ∧ pure_record U (pure_record (hs_dual U) (
        Concise.ContactInput.datum (Links U) ∧ rax_solution (Links U) e U (hs_dual U) ∧
        (∀ x d, U x e d → d≠o →
          ∃ i j u v M N, U i j u ∧ U j i v ∧ LinkedPair U M N ∧ M d u ∧ N e v) ∧
        (∀ a b c d x y, U a b x → U c d y →
          ∃ i j u v, U i j u ∧ U j i v ∧
            (∀ z, (U x y z ↔ U u v z) ∧ (U y x z ↔ U v u z) ∧
              (hs_dual U x y z ↔ hs_dual U u v z) ∧ (hs_dual U y x z ↔ hs_dual U v u z)) ∧
            ((∃ M N, LinkedPair U M N ∧ M x u ∧ N y v) ↔
              (Origin (Links U) x ↔ Origin (Links U) y))) ∧
        (∀ S : Y → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger U S T) ∧
        ∀ Z T, pure_chain U (hs_dual U) Z T →
          (VerifiedBit U T ↔ Z) ∧ (VerifiedBit (hs_dual U) T ↔ Z))) := by
  obtain ⟨Y,U,a,b,c,_,r,_,s,_⟩ := hs_exact_table_example
  have copy := (hs_echo_criterion r).mp ((hs_exact_admission r).mpr s)
  obtain ⟨input,sol,_,_,all,grow,back⟩ :=
    pure_record_read (pure_record_read ((hs_echo_record r).mp copy))
  exact ⟨Y,U,a,b,c,r,(au_both (rax_solution_iff.mp sol)).mpr
    ⟨input,sol,copy,all,grow,back⟩⟩

#print axioms hs_echo_every
#print axioms hs_echo_datum
#print axioms hs_echo_record
#print axioms hs_echo_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
