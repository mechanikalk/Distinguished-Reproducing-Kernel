import BCuBalance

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- A single set of omissions for all comparisons of the counts and
    the signed totals. This part needs only distinct rational pairs. -/
def BCuOutput (Q : X → X → Prop) (e o A B h n : X) (G : X → X → Prop) : Prop :=
  ∃ t g, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ am_mul Q e o t h g ∧
    rc_count Q e o g ∧ ¬ SameRow Q g o ∧
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g → BCuGrid Q e o A B h n G p) ∧
    BCuReading Q e o A B h g n G ∧
    ∀ l j, rc_count Q e o l → IntrinsicSum Q l e j →
      BOFades Q e o (BUCoeff Q e o A B h) j → ∀ r, rc_count Q e o r → ¬ SameRow Q r o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p r ∧ BCuGrid Q e o A B h n G p ∧
          BSpSame Q e o (BUCoeff Q e o A B h) l p

theorem bcu_output (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BCuList Q e o A B i G) (ie : IntrinsicSum Q i e n) :
    BCuOutput Q e o A B h n G := by
  obtain ⟨t,ht,nt,counts⟩ := bcu_loss_count w hA hB path ie
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨g,hg,th⟩ := cd_mul w ht hh
  have ng := aq_live w th nt nh
  have localGrid : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g → BCuGrid Q e o A B h n G p := by
    intro p hp pg
    have ph : ¬ CountDvd Q e o p h :=
      fun hit => pg (cd_trans w hit ⟨t,ht,aq_comm w th (cd_axis w hh)⟩)
    obtain ⟨m,c,r,N,pp,read,grid,cn⟩ := counts p hp (fun hit => pg (cd_trans w hit ⟨h,hh,th⟩))
    exact ⟨ph,m,c,r,N,pp,read,grid,cn,bcu_balance w hA hB mask hp ph grid⟩
  exact ⟨t,g,ht,nt,th,hg,ng,localGrid,bcu_reading w hA hB mask ht nt th counts,
    fun _ _ hi ij fade _ => bcu_signed w hA hB mask hg ng localGrid hi ij fade⟩

#print axioms BCuOutput
#print axioms bcu_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
