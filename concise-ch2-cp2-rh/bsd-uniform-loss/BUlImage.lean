import BUlSlots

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

/-- Read one allowed position per full prime block. Multiplicativity
    applies on the very same layer since the output for the cofactor
    cannot pick up a prime absent from that cofactor. -/
theorem bul_image (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hq : rc_count Q e o q) (slots : BUlSlots Q e o h q G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (keep : BSpAvoid Q e o h n) :
    ∃ m y, BUlRoot Q e o q n m ∧ G m y ∧ ¬ SameRow Q y o := by
  refine row_count_descent w (fun n => ¬ SameRow Q n o → BSpAvoid Q e o h n →
    ∃ m y, BUlRoot Q e o q n m ∧ G m y ∧ ¬ SameRow Q y o) ?_ hn nn keep
  intro n hn ih nn keep
  rcases hs_row_cases w n e with ne|ne
  · obtain ⟨a,na,ha⟩ := bmo_pow w hn hq
    exact ⟨e,e,⟨hn,nn,count_one w,am_one_live w,⟨a,na,a,ha,am_one_left⟩,
      fun x _ hx _ _ _ => cd_move w (show CountDvd Q e o e x from ⟨x,hx,am_one_left⟩)
        (am_rev ne) am_refl⟩,one,am_one_live w⟩
  obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn ne
  obtain ⟨k,b,j,block⟩ := bx_block_exists w hn nn hp pn
  obtain ⟨hb,nb,_,_,_,_,_,drop⟩ := bx_block_info w block
  obtain ⟨_,nk,pow,hj,pj,bj⟩ := block
  have nj := fun jo => pj (cd_zero w hp.1 jo)
  have jn : CountDvd Q e o j n := ⟨b,hb,aq_comm w bj (cd_axis w hj)⟩
  obtain ⟨m,y,root,my,ny⟩ := ih j hj drop nj (fun r hr rj => keep r hr (cd_trans w rj jn))
  obtain ⟨u,ju,mu⟩ := root.2.2.2.2.1
  have pm : ¬ CountDvd Q e o p m := fun hit => pj (bul_factor w hj ju hp (cd_trans w hit mu))
  obtain ⟨a,d,x,pa,letter,dx,nx⟩ := slots p k b hp (keep p hp pn) nk pow
  have cop : CountCoprime Q e o b j := by
    intro v hv vb vj
    obtain ⟨_,_,vy⟩ := id vb
    have nv := fun vo => nb ((am_zero w vy).mpr (.inl vo))
    refine (hs_row_cases w v e).resolve_right ?_
    intro nv'
    obtain ⟨r,hr,rv⟩ := count_prime_factor w hv nv nv'
    have pr := bnp_power_prime w hp pow hr (cd_trans w rv vb)
    exact pj (cd_move w (cd_trans w rv vj) (am_rev pr) am_refl)
  obtain ⟨v,_,dm⟩ := cd_mul w letter.2.2.1 root.2.2.1
  have both := bul_join w letter root bj dm cop
  obtain ⟨z,vz⟩ := data.1 v both.2.2.1 both.2.2.2.1
  exact ⟨v,z,both,vz,aq_live w (fac p a d m v x y z hp pa root.2.2.1 pm dm dx my vz) nx ny⟩

#print axioms bul_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
