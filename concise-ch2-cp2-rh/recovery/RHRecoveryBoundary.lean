import RHRecoveryTests
import RHFrameObstruction
import RHCancelBoundary
import RHShearControls

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop}

/-- The self-motion clause of the historical input can hold at a
    mark with a total, single-valued table and strict growth, even
    though no mark admits any of the historical frames. -/
theorem recovery_boundary :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop)
      (K : X → X → X → Prop),
    (∀ D, pmv_pair Q D D → sgl_row Q e D) ∧
    (∀ x y, ∃ z, K x y z ∧ ∀ t, K x y t → t=z) ∧
    (∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v → ∀ z, K x y z ↔ K u v z) ∧
    FrameGrowth Q K o M ∧
    (∀ i a N, ¬ sgl_frame Q i a N) ∧ ¬ Concise.ContactInput.datum Q := by
  obtain ⟨X,Q,e,o,f,M,D,K,_,_,_,_,_,_,_,_,_,_,_,_,_,total,_,unit,_,kt,_,_,_,_,keep,
    growth,_,_,_,absent,_,no⟩ := frame_missing_access
  refine ⟨X,Q,e,o,M,K,?_,kt,keep,growth,
    fun i a N fr => absent i (frame_access_iff.mpr ⟨a,N,fr⟩),no⟩
  intro D p x u v eu xv
  obtain ⟨t,et,_⟩ := total e x
  have uv := (unit D p e x u v eu xv t).mp et
  exact fun H J q => (et.2 H J q).trans (uv.2 H J q).symm

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)
open Double

/-- Even the exact Hermitian value, including zero, survives every
    paired test in the four-coordinate example. -/
theorem recovery_hermitian :
    let Q := Double.rel (F := Complex)
    ∀ A B, Contact.Paired Q A B → ∀ x y u v, A x u → B y v → h4 x y = h4 u v := by
  intro Q A B p x y u v xu yv
  apply Double.match_iff.mp
  intro H G h i j xi uj
  obtain ⟨b,act⟩ := Double.paired_scalar p
  obtain ⟨c,test⟩ := Double.paired_scalar h
  obtain ⟨t,it⟩ := p.1.1 i
  have eq : t = j := by
    rw [act _ _ it,test _ _ xi,test _ _ uj,act _ _ xu,Double.scale_mul,Double.scale_mul,mulC b c]
  cases eq
  exact p.2.2 it yv

/-- Point recognition, return of all readings, exact invariance of
    every comparison, a four-cycle and a perpendicular motion together
    still allow failure of the local laws at every candidate pair. -/
theorem recovery_four :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ A B, Contact.Paired Q A B → ∀ x y u v, A x u → B y v → Contact.Match Q x y u v) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    (∃ R f, hs_perp_motion Q R ∧ R f e) ∧
    (¬ ∃ f, Q f f ∧ (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
     (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ∧
    ¬ ∃ i K L, rax_solution Q i K L := by
  obtain ⟨cells,box,cycle,motion,_⟩ := shear_four
  have none := cancel_four.2.2.2.2.2.2.1
  refine ⟨_,Double.rel (F:=Complex),e4,cells,box,?_,cycle,motion,?_,none⟩
  · exact fun A B p x y u v xu yv => Double.match_iff.mpr
      (recovery_hermitian A B p x y u v xu yv)
  intro h
  obtain ⟨_,K,L,s⟩ := recovery_tests.mpr ⟨cells,h⟩
  exact none ⟨e4,K,L,s⟩

#print axioms recovery_boundary
#print axioms recovery_hermitian
#print axioms recovery_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
