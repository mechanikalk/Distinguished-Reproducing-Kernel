import RHBasisProductLaw
import RHZonalReturn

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

/-- All cutoff and product intervals exist. The same result applies
    to every enumeration of each interval and every affine pair on
    the compact face or in the open ball. -/
def BasisAlgebra (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ x y, (∃ q t, hs_read Q e o true e x e y q t) ∧
    (rball Q e o x → rball Q e o y → ∃ q t, hs_read Q e o false e x e y q t)) ∧
  (∀ sign x y q t, hs_read Q e o sign e x e y q t → IntrinsicSum Q q t e ∧
    ∀ n, rc_count Q e o n → ∃ z, Aligned Q e z ∧
      ∀ r, BasisZonal Q e o sign n x y r ↔ r = z) ∧
  (∀ n, rc_count Q e o n →
    (∃ m I H, BandSegment Q e o n m I H) ∧
    (∀ m I H, BandSegment Q e o n m I H → BasisSolve Q e o I H ∧
      ∀ l A, Aligned Q e l → ZResponse Q e o K L l A → ZDegree Q e o n A →
        ∀ x y, Aligned Q e x → (BasisValue Q e o n x y ↔ BasisEval Q e o H A x y))) ∧
  ∀ a b, rc_count Q e o a → rc_count Q e o b →
    (∃ c, IntrinsicSum Q a b c ∧ rc_count Q e o c) ∧
    ∀ c a' b' c' I J N H G F, IntrinsicSum Q a b c →
      BandSegment Q e o a a' I H → BandSegment Q e o b b' J G → BandSegment Q e o c c' N F →
      ∃ A, BasisProductLaw Q e o a b c N H G F A

theorem basis_algebra (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BasisAlgebra Q e o K L := by
  refine ⟨?_,fun _ _ _ _ _ read => ⟨(hs_laws w read).1,
    fun _ hn => basis_zonal_total w pin hn read⟩,?_,?_⟩
  · intro x y
    refine ⟨hs_affine_compact w x y,?_⟩
    intro bx by'
    obtain ⟨q,t,read,_⟩ := hs_affine_ball w bx by'
    exact ⟨q,t,read⟩
  · intro n hn
    exact ⟨basis_segment w pin hn,fun _ _ _ seg => ⟨basis_solve w pin hn seg,
      fun _ _ rl law deg _ _ => basis_value_response w pin k' l' hn rl law deg seg⟩⟩
  intro a b ha hb
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨⟨c,ab,count_add w ha hb ab⟩,fun _ _ _ _ _ _ _ _ _ _ h l r s =>
    basis_product_law w pin l r s ha hb h⟩

#print axioms BasisAlgebra
#print axioms basis_algebra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
