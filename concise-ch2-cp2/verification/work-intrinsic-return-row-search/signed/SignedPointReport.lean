import SignedPathPoints
import SignedPathModels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)
open PencilMoves (zero_axis)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Both recorded statements concern the underlying return and the
    geometry. The point criterion is recovered from these records,
    without putting it in either one as part of the payload. -/
theorem hs_point_record :
    (WholeComparison K ∧ hs_point_return K) ↔
      ∃ e f o g, pure_record K (pure_record (hs_dual K)
        (ReturnsAt K e f o ∧ hs_geometry (Links K) e o g K (hs_dual K))) := by
  constructor
  · rintro ⟨whole,test⟩
    obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
    have paths := (hs_point_paths r).mp test
    obtain ⟨g,record⟩ := (hs_path_record r).mp paths
    obtain ⟨first,second⟩ := au_ready (rax_solution_iff.mp ((hs_path_pair r).mp paths))
    exact ⟨e,f,o,g,pure_record_write first (pure_record_write second
      ⟨r,pure_record_read (pure_record_read record)⟩)⟩
  rintro ⟨e,f,o,g,record⟩
  obtain ⟨r,geometry⟩ := pure_record_read (pure_record_read record)
  exact ⟨datum_full r.datum,(hs_point_paths r).mpr ((hs_path_pair r).mpr geometry.2.1)⟩

/-- Retain every earlier relation through the specified history,
    including the bound and products. These alone can still fail
    even this single-column request. -/
theorem hs_point_missing :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (r : ReturnsAt K e f o),
      WholeComparison K ∧ Expands K K ∧ History.Continues K e f o ∧
      joint_bound K e f o ∧ (∃ d, ordered_products r.spine d) ∧ ¬ hs_point_return K := by
  obtain ⟨X,K,e,f,o,r,whole,grow,run,bound,prod,bad⟩ := hs_path_failure
  exact ⟨X,K,e,f,o,r,whole,grow,run,bound,prod,fun t => bad ((hs_point_paths r).mp t)⟩

/-- The two-point NAND table has a blank origin. Its diagonal
    comparison is zero, so the entire column passes the two tests.
    A marked return would force a fresh row outside the carrier. -/
theorem hs_point_nand :
    ∃ K : Bool → Bool → Bool → Prop, (∀ a b z, K a b z ↔ z = (!(a && b))) ∧
      hs_point_return K ∧ ¬ WholeComparison K := by
  let T : Bool → Bool → Bool → Prop := fun a b z => z = (!(a && b))
  have row : ConstantRow T false true := fun _ => rfl
  have right : ∀ a, T a false true := by
    intro a
    cases a <;> rfl
  have no : ∀ z w, z=true → ConstantRow T z w → False := by
    rintro z w rfl h
    have p : w=true := h false
    have q : w=false := h true
    have bad : true=false := p.symm.trans q
    cases bad
  have blank : Origin (Links T) false := by
    rintro x (⟨z,w,h,c⟩|⟨z,w,h,c⟩)
    · exact no z w h c
    cases x <;> exact no z w h c
  have live : ¬ Origin (Links T) true := fun h => h true (.inl ⟨false,true,rfl,row⟩)
  have cut : ∀ w, Same (Links T) true false w → Same (Links T) true false w →
      Origin (Links T) w := by
    intro w h _
    cases w
    · exact blank
    exact (blank true ((h true (.inl rfl)).mpr (.inl ⟨false,true,rfl,row⟩))).elim
  have refl : Same (Links T) true false false := fun _ _ => Iff.rfl
  refine ⟨T,fun _ _ _ => Iff.rfl,?_,?_⟩
  · refine ⟨false,true,false,false,blank,rfl,rfl,
      ⟨true,true,true,false,live,live,live,cut,refl,refl,refl,refl,fun _ h _ => h⟩,?_⟩
    intro a x _
    exact ⟨true,false,false,false,true,true,rfl,rfl,
      ⟨true,true,true,false,live,live,live,cut,refl,refl,refl,refl,fun _ h _ => h⟩,
      right x,rfl,right x,rfl⟩
  intro whole
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  obtain ⟨_,_,_,y,_,_,fresh⟩ := hs_strict_stage r
    (Release.insert true (Release.single false)) ⟨false,.inl rfl⟩
  have member : y=false ∨ y=true := by
    cases y
    · exact .inl rfl
    exact .inr rfl
  exact fresh y member (fun _ => Iff.rfl)

/-- No input table or field parameter. The two constructed
    presentations both record the marked return and geometry,
    including the arithmetic used in the distinguishing question. -/
theorem hs_point_examples :
    ∃ (X Y : Type) (K : X → X → X → Prop) (U : Y → Y → Y → Prop)
      (e f o g : X) (i j k l : Y),
      (WholeComparison K ∧ hs_point_return K) ∧
      (WholeComparison U ∧ hs_point_return U) ∧
      pure_record K (pure_record (hs_dual K)
        (ReturnsAt K e f o ∧ hs_geometry (Links K) e o g K (hs_dual K))) ∧
      pure_record U (pure_record (hs_dual U)
        (ReturnsAt U i j k ∧ hs_geometry (Links U) i k l U (hs_dual U))) ∧
      ¬ tx_root (Links K) e o ∧ tx_root (Links U) i k ∧
      ∀ Q R, (Q=Links K ∨ Q=Links (hs_dual K)) → (R=Links U ∨ R=Links (hs_dual U)) →
        ¬ ∃ G, Bridge Q R G := by
  obtain ⟨X,Y,K,U,e,f,o,g,i,j,k,l,h,t,r,s,a,b,no,yes,apart⟩ := hs_path_models
  obtain ⟨p,q⟩ := au_ready (rax_solution_iff.mp ((hs_path_pair r).mp h.2))
  obtain ⟨v,w⟩ := au_ready (rax_solution_iff.mp ((hs_path_pair s).mp t.2))
  exact ⟨X,Y,K,U,e,f,o,g,i,j,k,l,⟨h.1,hs_point_draw r h.2⟩,⟨t.1,hs_point_draw s t.2⟩,
    pure_record_write p (pure_record_write q ⟨r,pure_record_read (pure_record_read a)⟩),
    pure_record_write v (pure_record_write w ⟨s,pure_record_read (pure_record_read b)⟩),
    no,yes,apart⟩


/-- One table of point comparisons on the input side. On the output
    side only the marked return and its simultaneous product and
    response laws are recorded. They recover the column test. -/
theorem hs_point_joint :
    (WholeComparison K ∧ hs_point_return K) ↔
      pure_record K (pure_record (hs_dual K)
        (∃ e f o, ∃ r : ReturnsAt K e f o, (∃ d, ordered_products r.spine d) ∧
          ∀ x, ∃ w, Temperature.Response K e f x 3 2 w)) := by
  constructor
  · rintro ⟨whole,test⟩
    obtain ⟨e,f,o,r⟩ := comparison_one.mp whole
    have paths := (hs_point_paths r).mp test
    obtain ⟨first,second⟩ := au_ready (rax_solution_iff.mp ((hs_path_pair r).mp paths))
    exact pure_record_write first (pure_record_write second
      ⟨e,f,o,r,(hs_path_products r).mp paths⟩)
  intro record
  obtain ⟨e,f,o,r,laws⟩ := pure_record_read (pure_record_read record)
  exact ⟨datum_full r.datum,(hs_point_paths r).mpr ((hs_path_products r).mpr laws)⟩

#print axioms hs_point_record
#print axioms hs_point_missing
#print axioms hs_point_nand
#print axioms hs_point_examples
#print axioms hs_point_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
