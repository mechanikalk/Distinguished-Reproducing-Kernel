import RHBasisWeights
import RHBasisSigned
import RHBasisSumClear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- One vector of weights works at all degrees and for both signs.
    Counts and the two factors fix the weights across enumerations. -/
def BasisProductLaw (Q : X → X → Prop) (e o a b c : X) (N : X → Prop)
    (H G F : (X → X → Prop) → X → Prop) (A : X → X → Prop) :=
  let C := BasisProduct Q e o H G (BasisEntry Q e o a) (BasisEntry Q e o b)
  BasisExpansion Q e o N F C A ∧
  BasisExpansion Q e o N F (BasisProduct Q e o G H (BasisEntry Q e o b) (BasisEntry Q e o a)) A ∧
  (∀ i j k I' J' N' H' G' F' B, BandSegment Q e o a i I' H' →
    BandSegment Q e o b j J' G' → BandSegment Q e o c k N' F' →
    BasisExpansion Q e o N' F' (BasisProduct Q e o H' G' (BasisEntry Q e o a) (BasisEntry Q e o b)) B →
    ∀ r, N r → ∀ x, A r x ↔ B r x) ∧
  (∀ j y, rc_count Q e o j → (C j y ↔ BasisRead Q e o F A j y)) ∧
  (∃ t, A c t ∧ ¬ SameRow Q t o) ∧
  (∀ x u v y, Aligned Q e x → BasisValue Q e o a x u → BasisValue Q e o b x v →
    am_mul Q e o u v y → F (fun i z => ∃ a m, A i a ∧ BasisValue Q e o i x m ∧ am_mul Q e o a m z) y) ∧
  (∀ sign x y q t, hs_read Q e o sign e x e y q t →
    ∃ u v z, (∀ r, BasisZonal Q e o sign a x y r ↔ r = u) ∧
      (∀ r, BasisZonal Q e o sign b x y r ↔ r = v) ∧ am_mul Q e o u v z ∧
      ∀ r, F (fun i s => ∃ d m, A i d ∧ BasisZonal Q e o sign i x y m ∧
        am_mul Q e o d m s) r ↔ r = z) ∧
  ∃ d, ∃ B U : X → X → Prop, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
    (∀ i r, N i → B i r → Whole Q e o r) ∧
    (∀ i r, N i → A i r → ∀ s, B i s ↔ am_mul Q e o d r s) ∧
    (∀ i r, N i → C i r → ∀ s, U i s ↔ am_mul Q e o d r s) ∧
    BasisVector Q e o N U ∧ BasisExpansion Q e o N F U B

theorem basis_product_law (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : BandSegment Q e o a a' I H) (right : BandSegment Q e o b b' J G)
    (target : BandSegment Q e o c c' N F)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c) :
    ∃ A, BasisProductLaw Q e o a b c N H G F A := by
  have va := basis_column (I:=I) w pin ha (fun i h => ((left.2.1 i).mp h).1)
  have vb := basis_column (I:=J) w pin hb (fun i h => ((right.2.1 i).mp h).1)
  have vec := basis_product_vector (N:=N) w pin left.1 right.1 va vb
  obtain ⟨A,exp,_⟩ := basis_solve w pin (count_add w ha hb ab) target _ vec
  obtain ⟨_,_,_,_,t,_,_,_,_,_,ct,live⟩ := basis_product_leading w pin left right target ha hb ab exp
  exact ⟨A,exp,basis_swap w pin left right ha exp,
    fun _ _ _ _ _ _ _ _ _ _ l r s h => basis_weights w pin left right target ha hb ab exp l r s h,
    fun _ _ => basis_degrees w pin left right target ha hb ab exp,⟨t,ct,live⟩,
    fun _ _ _ _ => basis_point w pin left right target ha hb ab exp,
    fun _ _ _ _ _ => basis_signed w pin left right target ha hb ab exp,
    basis_sum_clear w pin target.1 vec exp⟩

#print axioms BasisProductLaw
#print axioms basis_product_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
