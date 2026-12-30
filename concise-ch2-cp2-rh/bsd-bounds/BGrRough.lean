import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f : X}

/-- The same exceptional primes suffice for all products. Extracting
    a full prime power leaves a smaller input that still avoids them. -/
theorem bgr_rough (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (outside : BVOutside Q e o (fun p => BGrPower Q e o p G)) :
    ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ ∀ n x, rc_count Q e o n →
      ¬ SameRow Q n o → BSpAvoid Q e o t n → G n x → Box Q e o x n := by
  obtain ⟨t,ht,nt,all⟩ := outside
  refine ⟨t,ht,nt,?_⟩
  intro n x hn
  refine row_count_descent w (fun a => ∀ z, ¬ SameRow Q a o →
    BSpAvoid Q e o t a → G a z → Box Q e o z a) ?_ hn x
  intro a ha ih z na clean az
  rcases hs_row_cases w a e with ae|ne
  · exact ⟨e,count_one w,be_pos w ha na,.inl (data.2.2 a e z e ha na ae az one)⟩
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
  obtain ⟨k,d,m,block⟩ := bx_block_exists w ha na hp pa
  obtain ⟨hd,nd,_,_,_,_,_,lt⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hm,pm,dm⟩ := block
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  have ma : CountDvd Q e o m a := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
  have rest : BSpAvoid Q e o t m := fun q hq qm => clean q hq (cd_trans w qm ma)
  obtain ⟨u,du⟩ := data.1 d hd nd
  obtain ⟨v,mv⟩ := data.1 m hm nm
  exact bq_box_mul w (all p hp (clean p hp pa) k d u pow du)
    (ih m hm lt v nm rest mv) (fac p k d m a u v z hp pow hm pm dm du mv az) dm

#print axioms bgr_rough
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
