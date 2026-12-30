import BPtFixed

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Each signed corner is compared against the same rational v at
    the same prime, using the original row before any deletion. -/
def BPtMarks (Q : X → X → Prop) (e o A B h : X) (V : X → X → Prop) (v b p : X) : Prop :=
  ∀ x y, V x y → ∃ z c a n d q, IntrinsicSum Q y z o ∧ Within Q e o b c ∧
    BPtMark Q e o A B h (fun _ _ => False) (BUCoeff Q e o A B h) x y z c p a n d q ∧
    ¬ BVAt Q e o p v q

theorem bpt_corners (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (cube : BCuList Q e o A B s V)
    (poles : ∀ x y, V x y → BPoAt Q e o j j x)
    (rv : ZRational Q e o v) (clear : BPoClear Q e o j v) (hb : rc_count Q e o b) :
    BVOutside Q e o (BPtMarks Q e o A B h V v b) := by
  refine cube (fun _ H => (∀ x y, H x y → BPoAt Q e o j j x) →
      BVOutside Q e o (BPtMarks Q e o A B h H v b)) ?_ ?_ poles
  · exact fun _ _ _ => bv_all w (fun _ _ _ _ bad => False.elim bad)
  intro i l H x y ih _ pt _ every
  have old := ih (fun a u hit => every a u (.inl hit))
  obtain ⟨_,_,z,k,yz,_,_,seen⟩ := bpt_fixed w two prime hA hB mask nh
    (bo_begin (show SameRow Q o o from am_refl)) (bv_empty am_refl) pt
      (fun _ _ bad => False.elim bad) (every x y (.inr ⟨am_refl,am_refl⟩))
  refine bv_map (bv_join w old (seen v rv clear b hb)) ?_
  rintro p _ ⟨prior,c,a,n,d,q,_,bc,⟨gap,t,nt,cell⟩,_,_,miss⟩ u r (hit|⟨ux,ry⟩)
  · exact prior u r hit
  refine ⟨z,c,a,n,d,q,(ag_rows w (am_rev ry) am_refl am_refl).mp yz,bc,
    ⟨gap,t,nt,?_⟩,miss⟩
  rcases cell with ⟨lower,dq⟩|⟨lower,dq⟩
  · exact .inl ⟨bv_cell_move w lower (am_rev ux) am_refl am_refl,dq⟩
  exact .inr ⟨bv_cell_move w lower (am_rev ux) (am_rev ry) am_refl,dq⟩

#print axioms BPtMarks
#print axioms bpt_corners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
