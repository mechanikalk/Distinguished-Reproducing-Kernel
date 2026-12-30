import BYdRead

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

/-- Multiplicity is exactly the change in count, before any tail
    question is asked. The spacing and depth are held fixed. -/
theorem byd_multiple (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (first : BARead Q e o A B p F c r) (last : BARead Q e o A B p I b s)
    (bc : IntrinsicSum Q b ι c) (atp : BKAt Q e o G n p y)
    (mul : am_mul Q e o ι y μ)
    (left : BMvRead Q e o A B p i F G n u) (right : BMvRead Q e o A B p i I G n v) :
    IntrinsicSum Q v μ u := by
  have grp := an_group w
  have stride := bk_stride w data hp.1 hp.2.1
  have twice := bk_stride w stride hp.1 hp.2.1
  obtain ⟨c₁,_,d,a,x,j,z,old,ci,da,hx,hj,hz,eq⟩ := left
  obtain ⟨b₁,_,l,k,x₁,m,z₁,new,bi,lk,hx₁,hm,hz₁,eq'⟩ := right
  have ce := (ag_rows w (ba_single w last new).1 am_refl (ba_single w first old).1).mp bc
  have ld := bp_swap w ce ci bi
  obtain ⟨t,ea⟩ := grp.reversible.toProbeSum.total ι a
  have tk := grp.cancel (az_rotate w ld ea da) lk am_refl
  have ek := (ag_rows w am_refl am_refl tk).mp ea
  have sy := bo_sum_data w (bo_sum_data w stride)
  obtain ⟨α,β,γ,pz,ay,xα,uβ⟩ := be_square_rows w eq am_refl
    (sy.2.2 n n _ _ hn nn am_refl hj atp) am_refl am_refl
  obtain ⟨δ,η,θ,pz',ky,xδ,vη⟩ := be_square_rows w eq'
    ((bo_sum_data w (bo_sum_data w data)).2.2 n n _ _ hn nn am_refl hx₁ hx)
    (sy.2.2 n n _ _ hn nn am_refl hm atp)
    ((bo_sum_data w (bo_sum_data w twice)).2.2 n n _ _ hn nn am_refl hz₁ hz) am_refl
  have same := grp.single ((ag_rows w am_refl (am_congr w pz' pz am_refl am_refl) am_refl).mp xδ) xα
  have yβ := ad_right w grp ek mul ay ky
  obtain ⟨g,vy⟩ := grp.reversible.toProbeSum.total v μ
  have gβ := defect_assoc w vy yβ vη
  exact (ag_rows w am_refl am_refl
    (grp.cancel (an_swap w gβ) (an_swap w uβ) same)).mp vy


/-- One new mark subtracts one stride total. -/
theorem byd_loss (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (first : BARead Q e o A B p F c r) (last : BARead Q e o A B p I b s)
    (bc : IntrinsicSum Q b e c) (atp : BKAt Q e o G n p y)
    (left : BMvRead Q e o A B p i F G n u) (right : BMvRead Q e o A B p i I G n v) :
    IntrinsicSum Q v y u := by
  exact byd_multiple w data hp hn nn first last bc atp am_one_left left right

#print axioms byd_multiple
#print axioms byd_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
