import AbcRayLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r t z B V Y : X}

/-- The steps counted by the length of a squarefree product give
    distinct prime divisors. Keep the positions as counting rows. -/
theorem abc_layer_list (w : rw_marked Q e o f M D P)
    (len : CountLength Q e o r t) (cap : AbcCap Q e o r e) :
    ∃ R : X → X → Prop,
      (∀ i, rc_count Q e o i → Smaller Q e o i t →
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p r ∧ R i p) ∧
      ∀ i j p q, R i p → R j q → SameRow Q p q → SameRow Q i j := by
  refine tally_induct w len (fun a h => AbcCap Q e o a e →
    ∃ R : X → X → Prop,
      (∀ i, rc_count Q e o i → Smaller Q e o i h →
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p a ∧ R i p) ∧
      ∀ i j p q, R i p → R j q → SameRow Q p q → SameRow Q i j) ?_ ?_ cap
  · intro a h _ ho _
    refine ⟨fun _ _ => False,?_,fun _ _ _ _ bad _ _ => bad.elim⟩
    intro i hi ih
    exact (read_no_back w ih ⟨i,hi,an_swap w ((rc_add_zero w ho).mpr am_refl)⟩).elim
  intro p a b h u l hp ue prev ih pa hu one
  obtain ⟨ha,na⟩ := tally_input w prev
  obtain ⟨old,fresh⟩ := abc_single_strip w hp ha na pa one
  obtain ⟨R,supply,sep⟩ := ih old
  have hl := (ag_rows w am_refl ue am_refl).mp hu
  have hh := tally_output w (length_weight w) prev
  let S := fun i q => (R i q ∧ ¬ SameRow Q q p) ∨ (SameRow Q i h ∧ SameRow Q q p)
  refine ⟨S,?_,?_⟩
  · intro i hi il
    rcases abc_order w hh hi with hi'|low
    · exact ⟨p,hp,⟨a,ha,pa⟩,.inr ⟨count_bound_antisymm w (abc_radix_previous w hl il) hi',am_refl⟩⟩
    obtain ⟨q,hq,qa,iq⟩ := supply i hi low
    have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
    exact ⟨q,hq,cd_trans w qa ab,.inl ⟨iq,fun qp => fresh (cd_move w qa qp am_refl)⟩⟩
  intro i j q s iq js qs
  rcases iq with ⟨left,ne⟩|⟨ih',qp⟩
  · rcases js with ⟨right,_⟩|⟨_,sp⟩
    · exact sep i j q s left right qs
    exact (ne (am_trans qs sp)).elim
  rcases js with ⟨_,ne⟩|⟨jh,_⟩
  · exact (ne (am_trans (am_rev qs) qp)).elim
  exact am_trans ih' (am_rev jh)

/-- If Y ≤ tV, every prime in the radical gives a distinct positive
    quotient (p−1)/V strictly below t. There are too few such rows. -/
theorem abc_layer_width (w : rw_marked Q e o f M D P)
    (hV : rc_count Q e o V) (hY : rc_count Q e o Y) (nY : ¬ SameRow Q Y o)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (rad : AbcRadical Q e o B r) (len : CountLength Q e o r t) (v : am_mul Q e o t V z)
    (top : ∀ p, CountPrime Q e o p → CountDvd Q e o p B →
      Within Q e o p Y ∧ CongruentCount Q e o V p e) : Smaller Q e o z Y := by
  have ht := tally_output w (length_weight w) len
  have hz := count_mul w ht hV v
  refine (abc_order w hY hz).resolve_left ?_
  intro Yz
  have nt : ¬ SameRow Q t o := by
    intro to'
    have zo := (am_zero w v).mpr (.inl to')
    obtain ⟨g,hg,Yg⟩ := Yz
    exact nY (ro_proper w (roc_nonnegative w hY) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl zo).mp Yg)).1
  obtain ⟨k,hk,ke⟩ := (rc_cases ht).resolve_left nt
  have rB := (rad.2 B hB).mpr (fun _ _ _ _ div => div)
  obtain ⟨R,supply,sep⟩ := abc_layer_list w len (abc_radical_single w hB nB rad)
  let S := fun i u => ∃ q m p, IntrinsicSum Q u e q ∧ am_mul Q e o V q m ∧
    IntrinsicSum Q m e p ∧ R i p
  have slots : ∀ i, rc_count Q e o i → Smaller Q e o i t →
      ∃ u, rc_count Q e o u ∧ Smaller Q e o u k ∧ S i u := by
    intro i hi it
    obtain ⟨p,hp,pr,ip⟩ := supply i hi it
    obtain ⟨pY,pe⟩ := top p hp (cd_trans w pr rB)
    obtain ⟨m,hm,me⟩ := (rc_cases hp.1).resolve_left hp.2.1
    obtain ⟨q,hq,Vq⟩ := residue_gap_dvd w hV hm (an_swap w me) (residue_symm pe)
    have nq : ¬ SameRow Q q o := by
      intro qo
      have mo := (am_zero w Vq).mpr (.inr qo)
      exact hp.2.2.1 (am_rev ((rc_add_zero w mo).mp (an_swap w me)))
    obtain ⟨u,hu,uq⟩ := (rc_cases hq).resolve_left nq
    have mz := (abc_order w hz hm).resolve_left (fun zm =>
      read_no_back w ⟨e,count_one w,am_one_live w,me⟩ (within_trans w pY (within_trans w Yz zm)))
    have qt := smaller_cancel w hq ht hV Vq (aq_comm w v (cd_axis w hV)) mz
    have qk := abc_radix_previous w ke qt
    have uk := (abc_order w hk hu).resolve_left (fun ku =>
      read_no_back w ⟨e,count_one w,am_one_live w,uq⟩ (within_trans w qk ku))
    exact ⟨u,hu,uk,q,m,p,uq,Vq,me,ip⟩
  have tk : Within Q e o t k := by
    refine abc_pigeon w ht hk slots ?_
    rintro i j u a ⟨q,m,p,uq,Vq,me,ip⟩ ⟨b,c,d,ab,Vb,ce,jd⟩ ua
    have qb := (an_group w).single ((ag_rows w ua am_refl am_refl).mp uq) ab
    have mc := am_congr w Vq Vb am_refl qb
    exact sep i j p d ip jd ((an_group w).single ((ag_rows w mc am_refl am_refl).mp me) ce)
  exact read_no_back w ⟨e,count_one w,am_one_live w,ke⟩ tk

#print axioms abc_layer_list
#print axioms abc_layer_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
