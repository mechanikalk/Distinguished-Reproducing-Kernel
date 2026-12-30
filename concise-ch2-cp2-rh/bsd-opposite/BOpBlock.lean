import BIvReturn
import CountCRT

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

/-- A residue d modulo d² forces the cofactor to be one more than
    a multiple of d. Thus all primes of d have been removed from it. -/
theorem bop_cofactor (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ne : ¬ SameRow Q d e)
    (dd : am_mul Q e o d d b) (hit : CongruentCount Q e o b i d) :
    ∃ q, rc_count Q e o q ∧ ¬ SameRow Q q o ∧ BSpAvoid Q e o d q ∧ am_mul Q e o d q i := by
  have hb := count_mul w hd hd dd
  have grp := an_group w
  have base : CountDivision Q e o b d o d :=
    ⟨rc_null am_refl,hd,cd_drop w hd hd (aq_live w dd nd nd) dd ne,o,
      am_zero_right w (cd_axis w hb),(grp.reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨l,_,_,left,right⟩ := hit
  obtain ⟨hl,_,_,v,bl,vd⟩ := residue_move w left (residue_unique w hb right base).2
  obtain ⟨a,ha,dl⟩ := cd_mul w hd hl
  obtain ⟨q,aq⟩ := grp.reversible.toProbeSum.total a e
  have hq := rc_succ ha aq
  obtain ⟨z,_,dq⟩ := cd_mul w hd hq
  have vz := ag_distrib w aq (bhc_assoc w dd dl bl) (am_one_right w (cd_axis w hd)) dq
  refine ⟨q,hq,roc_live w ha aq,?_,am_move w dq am_refl am_refl (grp.single vz vd)⟩
  intro p hp pq pd
  obtain ⟨t,ht,pt⟩ := cd_diff w hp.1 (count_one w) (cd_trans w pd ⟨l,hl,dl⟩) pq aq
  exact hp.2.2.1 (factor_one w hp.1 ht pt).1

/-- Each offset uses a spacing avoiding the whole preceding modulus.
    The new congruence fixes its cofactor without disturbing earlier offsets. -/
theorem bop_block (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (hg : rc_count Q e o g) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (step : ∀ t r, rc_count Q e o t → ¬ SameRow Q t o → rc_count Q e o r →
      ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Smaller Q e o r d ∧ BSpAvoid Q e o t d ∧
        ∀ q i x y, rc_count Q e o q → ¬ SameRow Q q o → BSpAvoid Q e o d q →
          am_mul Q e o d q i → G i x → am_mul Q e o m x y → Box Q e o y i) :
    ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      ∀ z j i x y, rc_count Q e o z → CongruentCount Q e o u z a →
        rc_count Q e o j → Within Q e o j n → IntrinsicSum Q z j i →
          G i x → am_mul Q e o m x y → Box Q e o y i := by
  have grp := an_group w
  obtain ⟨N,nN⟩ := grp.reversible.toProbeSum.total n e
  have block : ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      ∀ z j i x y, rc_count Q e o z → CongruentCount Q e o u z a →
        rc_count Q e o j → Smaller Q e o j N → IntrinsicSum Q z j i →
          G i x → am_mul Q e o m x y → Box Q e o y i := by
    refine rc_induct (rc_succ hn nN) (fun b => ∃ a u,
      rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      ∀ z j i x y, rc_count Q e o z → CongruentCount Q e o u z a →
        rc_count Q e o j → Smaller Q e o j b → IntrinsicSum Q z j i →
          G i x → am_mul Q e o m x y → Box Q e o y i) ?_ ?_
    · intro b bo
      refine ⟨g,k,hg,hk,nk,fun _ cg => cg,?_⟩
      rintro z j i x y _ _ hj ⟨v,hv,nv,jv⟩
      exact (nv (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl bo).mp jv)).2).elim
    rintro s b hs ⟨a,u,ha,hu,nu,sub,prev⟩ sb
    obtain ⟨d,hd,nd,bd,avoid,bound⟩ := step u b hu nu (rc_succ hs sb)
    obtain ⟨r,hr,_,sr⟩ := bh_then w ⟨e,count_one w,sb⟩ bd
    obtain ⟨v,_,nv,ev⟩ := bh_then w ⟨s,hs,an_swap w sb⟩ bd
    have ne : ¬ SameRow Q d e :=
      fun de => nv (grp.cancel ev (grp.reversible.toProbeSum.zero (ra_origin w) e).2 de)
    obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
    have nl := aq_live w dd nd nd
    have cop : CountCoprime Q e o u l := by
      intro c hc cu cl
      rcases hs_row_cases w c e with ce|nc
      · exact ce
      have live : ¬ SameRow Q c o := by
        obtain ⟨t,_,ct⟩ := cu
        exact fun co => nu ((am_zero w ct).mpr (.inl co))
      obtain ⟨p,hp,pc⟩ := count_prime_factor w hc live nc
      have pd := count_euclid w hp hd hd dd (cd_trans w pc cl)
      exact (avoid p hp (pd.elim (fun h => h) (fun h => h)) (cd_trans w pc cu)).elim
    obtain ⟨k₁,hk₁,ul⟩ := cd_mul w hu hl
    obtain ⟨A,hA,_,_,_,both⟩ := count_crt w hu hl nu nl ul cop ha hr
    refine ⟨A,k₁,hA,hk₁,aq_live w ul nu nl,fun z zA => sub z ((both z).1.mpr zA).1,?_⟩
    rintro z j i x y hz zA hj ⟨g,hg,ng,jg⟩ ji ix mx
    obtain ⟨old,new⟩ := (both z).1.mpr zA
    obtain ⟨h,hh,hg'⟩ := (rc_cases hg).resolve_left ng
    obtain ⟨p,jh⟩ := grp.reversible.toProbeSum.total j h
    have ps := rc_injective w (defect_assoc w jh hg' jg) sb am_refl
    have js := (ag_rows w am_refl am_refl ps).mp jh
    rcases hs_row_cases w h o with ho|nh
    · have eq := (rc_add_zero w ho).mp js
      have rd := (ag_rows w am_refl (am_rev eq) am_refl).mp (an_swap w sr)
      obtain ⟨q,hq,nq,keep,dq⟩ := bop_cofactor w hd nd ne dd
        (residue_add_right w hl nl new hj ji rd)
      exact bound q i x y hq nq keep dq ix mx
    exact prev z j i x y hz old hj ⟨h,hh,nh,js⟩ ji ix mx
  obtain ⟨a,u,ha,hu,nu,sub,all⟩ := block
  exact ⟨a,u,ha,hu,nu,sub,fun z j i x y hz za hj jn =>
    all z j i x y hz za hj (bh_then w jn ⟨e,count_one w,am_one_live w,nN⟩)⟩

#print axioms bop_cofactor
#print axioms bop_block
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
