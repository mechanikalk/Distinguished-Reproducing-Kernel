import ReturnSymHistory
import ReturnSymShift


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

/-- The input, its recovery rule and the readback law can themselves
    be recorded at every finite depth. Only input records are read
    in the reverse direction. -/
theorem sy_fold (n : Nat) :
    let R := fold_record K n
    cl_datum K ↔ R (WholeComparison K) ∧ R (sy_table K) ∧
      R (sy_shift_datum (Links K)) ∧
      R (cl_datum K ↔ WholeComparison K ∧ sy_table K) ∧
      R (∀ e f o, ReturnsAt K e f o →
        (sy_table K ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T)) ∧
      R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro d
    obtain ⟨whole,test⟩ := sy_exact.mp d
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    obtain ⟨_,e,o,g,c,_⟩ := ir_table_iff.mp d
    have put := fold_write r n
    exact ⟨put _ whole,put _ test,put _ (sy_shift_equiv.mpr ⟨e,o,g,c⟩),
      put _ sy_exact,put _ (fun _ _ _ t => sy_table_growth t),(fold_rules r n).1⟩
  intro h
  exact sy_exact.mpr ⟨fold_read n _ h.1,fold_read n _ h.2.1⟩

/-- Even the product laws, ordinary expansion, decay threshold and
    successful singleton extensions together do not force the test. -/
theorem sy_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      WholeComparison K ∧ Expands K K ∧ (∃ D, ordered_products r.spine D) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
      ¬ sy_table K ∧ ∀ h, ¬ Origin (Links K) h → ¬ sy_pair K h := by
  obtain ⟨X,K,e,f,o,r,ex,_,prod,_,dec,_,_,one,gap⟩ := cl_skew
  exact ⟨X,K,e,f,o,r,datum_full r.datum,ex,prod,dec,one,
    fun t => gap ((sy_table_iff r).mp t),fun _ nh g => gap ((sy_pair_iff r nh).mp g)⟩

/-- Closed example. The two different orientations occur inside
    a growing table. Its two nonzero products have opposite adjoint
    signs simultaneously for both forms. -/
theorem sy_example :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      let p := r.spine
      let Z := polar_code_zero p
      let E := polar_code_one (Links K) e
      let base := (E,Z,Z)
      let U := (E,Z)
      WholeComparison K ∧ sy_table K ∧ sy_shift_datum (Links K) ∧
      (∀ n, fold_record K n (sy_table K ∧
        (cl_datum K ↔ WholeComparison K ∧ sy_table K) ∧
        (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P))) ∧
      (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ∃ b a T i j, ∃ I : polar_code_carrier (Links K) e, K b e a ∧ K e b a ∧ cl_larger K (fun z => z=e ∨ z=b) T ∧
        T i ∧ T j ∧ i≠j ∧ Cycle.OrthogonalOutputs K i j ∧
        I.val i ∧ (polar_code_neg p I).val j ∧ ordered_phase p I ∧
        ordered_products p (ordered_scale p I) ∧
        let B := ordered_boost p U
        let C := ordered_compact p (ordered_scale p I U)
        let S := fun x => B (B x)
        let A := fun x => C (B x)
        ¬ polar_code_eq (S base).1 Z ∧ ¬ polar_code_eq (A base).1 Z ∧
        (∀ x, ordered_eq3 (A (S x)) (S (A x)) ∧
          ordered_eq3 (A (A x)) (ordered_act p (polar_code_neg p E) (S (S x)))) ∧
        ∀ t : Bool, let H := cond t (joint_positive p) (joint_negative p)
          ∀ x y, polar_code_eq (H (S x) y) (H x (S y)) ∧
            polar_code_eq (H (A x) y) (polar_code_neg p (H x (A y))) := by
  obtain ⟨X,K,d,_⟩ := cl_exists
  obtain ⟨whole,test⟩ := sy_exact.mp d
  obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
  obtain ⟨b,a,t,fresh,be,eb,ee,edge⟩ := sy_seed r r.active
  obtain ⟨T,grow⟩ := (sy_table_pair r r.active).mp test b a fresh be eb
  obtain ⟨x,y,i,j,_,_,ti,tj,_,_,xy,yx,ij,ne,_⟩ := sy_force r
    ⟨b,e,.inr rfl,.inl rfl,be⟩ ⟨e,e,.inl rfl,.inl rfl,ee⟩ edge grow
  have hit : Cycle.OrthogonalOutputs K i j := ⟨⟨x,y,xy,yx⟩,ij⟩
  obtain ⟨I,ii,nj,ph,law,read⟩ := sy_chosen r hit
  let U := (polar_code_one (Links K) e,polar_code_zero r.spine)
  have live : ¬ ordered_eq2 U (polar_code_zero r.spine,polar_code_zero r.spine) := by
    intro z
    have eq := (polar_code_ext.mp z.1 o).mpr (polar_code_zero_read r.spine)
    exact r.active (polar_code_unique eq (polar_code_one_read _ _) ▸ r.spine.origin)
  obtain ⟨ns,na,_⟩ := read U live
  obtain ⟨_,a',b',g,c,_⟩ := ir_table_iff.mp d
  exact ⟨X,K,e,f,o,r,whole,test,sy_shift_equiv.mpr ⟨a',b',g,c⟩,
    fun n => fold_write r n _ ⟨test,sy_exact,ir_fold (ir_table_iff.mp d).2⟩,
    (sy_expand r test).2,b,a,T,i,j,I,be,eb,grow,ti,tj,ne,hit,ii,nj,ph,law,ns,na,sy_products r law U⟩

#print axioms sy_fold
#print axioms sy_gap
#print axioms sy_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
