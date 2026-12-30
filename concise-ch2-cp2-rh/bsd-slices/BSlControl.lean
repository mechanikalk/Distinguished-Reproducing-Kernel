import BSlMark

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The same first choice that fails freedom in the rational cube
    still admits the marked prime comparison after two passes. -/
def BSlControl (Q : X → X → Prop) (e o : X) : Prop :=
  ∃ A h q G, IntrinsicSum Q e A o ∧ Whole Q e o A ∧ BUMask Q e o A o h ∧
    ¬ SameRow Q h o ∧ BUPoint Q e o A o o o ∧ BUPoint Q e o A o e o ∧
    ¬ BUFree Q e o A o (fun _ => False) o ∧ IntrinsicSum Q e e q ∧
    BORepeat Q e o (BUCoeff Q e o A o h) q G ∧
    BVOutside Q e o (BSlMark Q e o A o h q
      (BVInsert Q (BVInsert Q (fun _ _ => False) o o) e o) G)

theorem bsl_control (w : rw_marked Q e o f M D P) : BSlControl Q e o := by
  obtain ⟨A,h,q,_,_,_,eA,hA,mask,nh,first,second,no,_,two,_⟩ := bcu_control w
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have list := bv_insert (bv_empty am_refl) zero first (fun _ _ bad => bad.elim)
  have other := bv_insert list two second (by
    rintro _ _ (bad|⟨ao,_⟩) eq
    · exact bad.elim
    exact am_one_live w (am_trans eq ao))
  obtain ⟨G,path⟩ := bo_supply (F:=BUCoeff Q e o A o h) (rc_succ (count_one w) two)
  exact ⟨A,h,q,G,eA,hA,mask,nh,first,second,no,two,path,
    bsl_marks w hA (.inl (rc_null am_refl)) mask nh path other⟩

theorem bsl_extend (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p b y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
      BSlFork Q e o (BUCoeff Q e o A B h) G i p b y := by
  obtain ⟨p,_,hp,_,miss,b,y,fork⟩ :=
    bv_witness w (bv_join w (bv_keep ht nt) (bsl_fresh w hA hB mask nh path))
  exact ⟨p,b,y,hp,miss,fork⟩

#print axioms BSlControl
#print axioms bsl_control
#print axioms bsl_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
