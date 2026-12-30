import BCrSmall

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

/-- The same finite support allows every exponent, including zero.
    Only one local bound is spent when a prime is added to the support. -/
theorem bcr_support (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (localBox : BGrLocal Q e o c G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ d a b, rc_count Q e o d → ¬ SameRow Q d o →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p d → CountDvd Q e o p t) →
      G d a → am_mul Q e o k d b → Box Q e o a b := by
  refine count_prime_induction w ht nt (fun s =>
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ d a b, rc_count Q e o d → ¬ SameRow Q d o →
      (∀ p, CountPrime Q e o p → CountDvd Q e o p d → CountDvd Q e o p s) →
      G d a → am_mul Q e o k d b → Box Q e o a b) ?_ ?_
  · intro s se
    refine ⟨e,count_one w,am_one_live w,?_⟩
    intro d a b hd nd only da eb
    have de : SameRow Q d e := by
      refine (hs_row_cases w d e).resolve_right ?_
      intro ne
      obtain ⟨p,hp,pd⟩ := count_prime_factor w hd nd ne
      exact bsp_avoid_unit w d p hp pd (cd_move w (only p hp pd) am_refl se)
    exact ⟨e,count_one w,be_pos w (count_mul w (count_one w) hd eb)
      (aq_live w eb (am_one_live w) nd),.inl (data.2.2 d e a e hd nd de da one)⟩
  rintro p s t hp hs _ ⟨k,hk,nk,prev⟩ ps
  obtain ⟨l,hl,ck⟩ := cd_mul w hc hk
  refine ⟨l,hl,aq_live w ck nc nk,?_⟩
  intro d a b hd nd only da lb
  have last : ∀ m, CountDvd Q e o m d → ¬ CountDvd Q e o p m →
      ∀ q, CountPrime Q e o q → CountDvd Q e o q m → CountDvd Q e o q s := by
    intro m md pm q hq qm
    refine (count_euclid w hq hp.1 hs ps (only q hq (cd_trans w qm md))).resolve_left ?_
    exact fun qp => pm (cd_move w qm (bhc_prime w hq hp qp) am_refl)
  rcases cd_decide w hp.1 hd with pd|miss
  · obtain ⟨j,u,m,block⟩ := bx_block_exists w hd nd hp pd
    obtain ⟨hu,nu,_,_,_,_,_,_⟩ := bx_block_info w block
    obtain ⟨_,_,pow,hm,pm,um⟩ := block
    have nm := fun mo => pm (cd_zero w hp.1 mo)
    obtain ⟨x,ux⟩ := data.1 u hu nu
    obtain ⟨y,my⟩ := data.1 m hm nm
    obtain ⟨z,_,cu⟩ := cd_mul w hc hu
    obtain ⟨v,_,km⟩ := cd_mul w hk hm
    exact bq_box_mul w (localBox p j u x z hp pow ux cu)
      (prev m y v hm nm (last m ⟨u,hu,aq_comm w um (cd_axis w hm)⟩ pm) my km)
      (fac p j u m d x y a hp pow hm pm um ux my da) (aq_quad w ck um cu km lb)
  obtain ⟨v,hv,kd⟩ := cd_mul w hk hd
  have cv := bhc_assoc w ck kd lb
  exact be_extent w (be_mono w hv (be_pos w hc nc) (am_one_right w (cd_axis w hv))
    (aq_comm w cv (cd_axis w hv))) (prev d a v hd nd (last d (cd_self w hd) miss) da kd)

#print axioms bcr_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
