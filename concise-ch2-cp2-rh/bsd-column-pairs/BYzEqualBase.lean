import BYzSum
import BYzSquareBase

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Agreement of the two original cubic values modulo p, read as
    either one or zero on the same rows. -/
def BYzEqual (Q : X → X → Prop) (e o A p x y v : X) : Prop :=
  ∃ a b, BYzCubic Q e o A x a ∧ BYzCubic Q e o A y b ∧
    ((BVAt Q e o p a b ∧ SameRow Q v e) ∨ (¬ BVAt Q e o p a b ∧ SameRow Q v o))

theorem byz_equal (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hx : rc_count Q e o x) :
    BYzData Q e o (BYzEqual Q e o A p x) := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨a,xa⟩ := byz_cubic w hA hx
    obtain ⟨b,yb⟩ := byz_cubic w hA hy
    obtain ⟨d,bd⟩ := (an_group w).reversible.onto b a
    have hd := bpo_diff w (byz_whole w hA hx xa) (byz_whole w hA hy yb) (an_swap w bd)
    rcases bcv_decide w hp hd with hit|miss
    · exact ⟨e,a,b,xa,yb,.inl ⟨⟨d,bd,hit⟩,am_refl⟩⟩
    refine ⟨o,a,b,xa,yb,.inr ⟨?_,am_refl⟩⟩
    intro ab
    exact miss (bv_blank w (bv_diff w hp (bv_equal w hp am_refl) ab bd
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2))
  · rintro _ _ _ ⟨_,_,_,_,⟨_,ve⟩|⟨_,vo⟩⟩
    · exact .inl (count_move w (count_one w) (am_rev ve))
    exact .inl (rc_null vo)
  rintro y z u v _ yz ⟨a,b,xa,yb,left⟩ ⟨c,d,xc,zd,right⟩
  have ac := byz_cubic_same w am_refl xa xc
  have bd := byz_cubic_same w yz yb zd
  rcases left with ⟨ab,ue⟩|⟨miss,uo⟩
  · exact am_trans ue (am_rev ((right.resolve_right
      (fun no => no.1 (bcv_at_move w ab ac bd))).2))
  exact am_trans uo (am_rev ((right.resolve_left
    (fun yes => miss (bcv_at_move w yes.1 (am_rev ac) (am_rev bd)))).2))

theorem byz_equal_flip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hit : BYzEqual Q e o A p x y v) :
    BYzEqual Q e o A p y x v := by
  obtain ⟨a,b,xa,yb,eq⟩ := hit
  refine ⟨b,a,yb,xa,?_⟩
  rcases eq with ⟨ab,ve⟩|⟨miss,vo⟩
  · exact .inl ⟨byz_sq_rev w hp ab,ve⟩
  exact .inr ⟨fun ba => miss (byz_sq_rev w hp ba),vo⟩

theorem byz_other (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A) (hy : rc_count Q e o y) :
    BYzData Q e o (fun x c => BYzEqual Q e o A p x y c) := by
  have right := byz_equal w hp hA hy
  refine ⟨?_,fun x c hx hit => right.2.1 x c hx (byz_equal_flip w hp hit),
    fun x z a b hx xz first last => right.2.2 x z a b hx xz
      (byz_equal_flip w hp first) (byz_equal_flip w hp last)⟩
  intro x hx
  obtain ⟨a,hit⟩ := right.1 x hx
  exact ⟨a,byz_equal_flip w hp hit⟩

/-- The zero translation of the second cubic has the first cubic's
    value as its label exactly when the indicator is positive. -/
theorem byz_equal_label (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p)
    (yb : BYzCubic Q e o A y b) :
    BVAt Q e o p a b ↔ BCvValue Q e o A o p y a := by
  constructor
  · intro ab
    obtain ⟨r,s,cube,Ay,rs⟩ := yb
    exact ⟨r,s,b,b,cube,Ay,rs,(rc_add_zero w am_refl).mpr am_refl,byz_sq_rev w hp ab⟩
  rintro ⟨r,s,u,v,cube,Ay,rs,uv,va⟩
  have bu := byz_cubic_same w am_refl yb (show BYzCubic Q e o A y u from ⟨r,s,cube,Ay,rs⟩)
  have bv := am_trans bu ((rc_add_zero w am_refl).mp uv)
  exact bcv_at_move w (byz_sq_rev w hp va) am_refl (am_rev bv)

#print axioms BYzEqual
#print axioms byz_equal
#print axioms byz_equal_flip
#print axioms byz_other
#print axioms byz_equal_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
