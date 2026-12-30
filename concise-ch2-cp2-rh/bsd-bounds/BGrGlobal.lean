import BGrLocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f c : X}

/-- Remove a whole prime power from the input at each step. An exceptional
    prime costs one factor c, independent of its exponent. All other
    primes preserve the current multiplier. -/
theorem bgr_global (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (localBox : BGrLocal Q e o c G)
    (outside : BVOutside Q e o (fun p => BGrPower Q e o p G)) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ ∀ n x y, rc_count Q e o n →
      ¬ SameRow Q n o → G n x → am_mul Q e o k n y → Box Q e o x y := by
  obtain ⟨t,ht,nt,all⟩ := outside
  let cover := fun b n => ∀ p, CountPrime Q e o p → CountDvd Q e o p n →
    CountDvd Q e o p b ∨ BGrPower Q e o p G
  let through := fun i => ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
    ∀ b, rc_count Q e o b → ¬ SameRow Q b o → Within Q e o b i →
    ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → G n x →
      am_mul Q e o k n y → cover b n → Box Q e o x y
  have bound : through t := by
    refine rc_induct ht through ?_ ?_
    · intro i io
      refine ⟨e,count_one w,am_one_live w,?_⟩
      rintro b hb nb ⟨v,hv,bv⟩
      exact (nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl io).mp bv)).1).elim
    rintro i j _ ⟨k,hk,nk,prev⟩ ij
    obtain ⟨l,hl,ck⟩ := cd_mul w hc hk
    have nl := aq_live w ck nc nk
    refine ⟨l,hl,nl,?_⟩
    intro b _ nb bj n x y hn
    refine row_count_descent w (fun a => ∀ z r, ¬ SameRow Q a o → G a z →
      am_mul Q e o l a r → cover b a → Box Q e o z r) ?_ hn x y
    intro a ha ih z r na az la left
    rcases hs_row_cases w a e with ae|ne
    · exact ⟨e,count_one w,be_pos w (count_mul w hl ha la) (aq_live w la nl na),
        .inl (data.2.2 a e z e ha na ae az one)⟩
    obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
    obtain ⟨j',d,m,block⟩ := bx_block_exists w ha na hp pa
    obtain ⟨hd,nd,_,_,_,_,_,lt⟩ := bx_block_info w block
    obtain ⟨_,_,pow,hm,pm,dm⟩ := block
    have nm := fun mo => pm (cd_zero w hp.1 mo)
    have ma : CountDvd Q e o m a := ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
    obtain ⟨u,du⟩ := data.1 d hd nd
    obtain ⟨v,mv⟩ := data.1 m hm nm
    have uv := fac p j' d m a u v z hp pow hm pm dm du mv az
    have rest : cover b m := fun q hq qm => left q hq (cd_trans w qm ma)
    rcases left p hp pa with ⟨g,hg,pg⟩|good
    · have ng := fun go' => nb ((am_zero w pg).mpr (.inr go'))
      have gp := aq_comm w pg (cd_axis w hg)
      have gb := cd_drop w hg hp.1 nb gp hp.2.2.1
      have gj := bh_up w gb bj
      obtain ⟨q,hq,_,gq⟩ := id gj
      have gi := bqh_back w ij ⟨q,hq,gq⟩ (fun eq => read_no_back w gj
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
      have next : cover g m := by
        intro q hq qm
        rcases rest q hq qm with qb|ok
        · refine .inl ((count_euclid w hq hp.1 hg pg qb).resolve_left ?_)
          intro qp
          exact pm (cd_move w qm (bhc_prime w hq hp qp) am_refl)
        exact .inr ok
      obtain ⟨s,_,cd⟩ := cd_mul w hc hd
      obtain ⟨t',_,km⟩ := cd_mul w hk hm
      exact bq_box_mul w (localBox p j' d u s hp pow du cd)
        (prev g hg ng gi m v t' hm nm mv km next) uv (aq_quad w ck dm cd km la)
    obtain ⟨s,_,lm⟩ := cd_mul w hl hm
    exact bq_box_mul w (good j' d u pow du) (ih m hm lt v s nm mv lm rest)
      uv (packet_commute w lm dm la)
  obtain ⟨k,hk,nk,applyBound⟩ := bound
  refine ⟨k,hk,nk,?_⟩
  intro n x y hn nn nx kn
  refine applyBound t ht nt (bo_inside w) n x y hn nn nx kn ?_
  intro p hp _
  rcases cd_decide w hp.1 ht with hit|miss
  · exact .inl hit
  exact .inr (all p hp miss)

#print axioms bgr_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
