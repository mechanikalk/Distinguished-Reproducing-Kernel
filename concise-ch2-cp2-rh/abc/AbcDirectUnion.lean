import AbcDirectHit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {H T : X}

/-- Construct the simultaneous multiplier without a choice of a list
    or representatives. A prime power is always supplied by one degree. -/
theorem abc_direct_union (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (hH : rc_count Q e o H) :
    ∃ T, AbcDirectUnion Q e o a b c H T ∧ (¬ SameRow Q T o) ∧
      ∀ p k A, CountPrime Q e o p → (¬ SameRow Q k o) → rpow_at Q e o p k A →
        (CountDvd Q e o A T ↔ AbcDirectHit Q e o a b c H A) := by
  let S := fun i => ∃ T, AbcDirectUnion Q e o a b c i T ∧ (¬ SameRow Q T o) ∧
    ∀ p k A, CountPrime Q e o p → (¬ SameRow Q k o) → rpow_at Q e o p k A →
      (CountDvd Q e o A T ↔ AbcDirectHit Q e o a b c i A)
  refine rc_induct hH S ?_ ?_
  · intro i io
    have none {T : X} : ¬ AbcDirectHit Q e o a b c i T := by
      rintro ⟨_,_,_,_,_,_,_,_,hd,_,⟨_,hg,dg⟩,_⟩
      exact hd.2.1 (ro_proper w (roc_nonnegative w hd.1) (roc_nonnegative w hg)
        ((ag_rows w am_refl am_refl io).mp dg)).1
    refine ⟨e,⟨count_one w,?_⟩,am_one_live w,?_⟩
    · intro t ht
      exact ⟨fun _ _ _ hit => (none hit).elim,fun _ => ⟨t,ht,am_one_left⟩⟩
    intro p k A hp nk pk
    refine ⟨?_,fun hit => (none hit).elim⟩
    intro Ae
    obtain ⟨_,hg,pg⟩ := cd_trans w (abc_fold_divides w hp.1 nk pk) Ae
    exact (hp.2.2.1 (factor_one w hp.1 hg pg).1).elim
  rintro i j hi ⟨T,prev,nT,test⟩ ij
  rcases abc_direct_decide w (rc_succ hi ij) base.2.1 with ⟨hj,jb⟩|skip
  · obtain ⟨x,y,z,m,s,q,U,last⟩ := abc_direct_data w base hj.1 hj.2.1
    have hU := last.1.2.2.2.1
    have nU := (abc_direct_equal w base hj.2.1 last).1
    have cop : CountCoprime Q e o T U := by
      refine abc_direct_coprime w nT ?_
      intro p hp pT pU
      obtain ⟨d,X',Y,Z,M',S',Q',V,hd,db,di,first,pV⟩ :=
        (test p e p hp (am_one_live w) (rpow_one w (cd_axis w hp.1))).mp pT
      have diff : ¬ SameRow Q d j := by
        intro dj
        obtain ⟨g,hg,dg⟩ := di
        exact read_no_back w (show Smaller Q e o i j from ⟨e,count_one w,am_one_live w,ij⟩)
          ⟨g,hg,(ag_rows w dj am_refl am_refl).mp dg⟩
      exact hp.2.2.1 ((abc_direct_pair w base hd hj diff db first last).2.1 p hp.1 pV pU)
    obtain ⟨B,hB,TU⟩ := cd_mul w prev.1 hU
    have more {A : X} := abc_direct_hit_step w (T := A) base ij hj jb last
    refine ⟨B,⟨hB,?_⟩,aq_live w TU nT nU,?_⟩
    · intro t ht
      constructor
      · intro Bt A hA hit
        rcases more.mp hit with old|AU
        · exact (prev.2 t ht).mp (cd_trans w ⟨U,hU,TU⟩ Bt) A hA old
        exact cd_trans w AU (cd_trans w ⟨T,prev.1,aq_comm w TU (cd_axis w hU)⟩ Bt)
      intro all
      have Tt := (prev.2 t ht).mpr (fun _ hA hit => all _ hA (more.mpr (.inl hit)))
      have Ut := all U hU (more.mpr (.inr (cd_self w hU)))
      exact crt_product_dvd w prev.1 hU TU cop Tt Ut
    intro p k A hp nk pk
    have join := abc_direct_join w prev.1 nT hU nU TU cop hp pk
    constructor
    · intro AB
      rcases join.mp AB with AT|AU
      · exact more.mpr (.inl ((test p k A hp nk pk).mp AT))
      exact more.mpr (.inr AU)
    intro hit
    rcases more.mp hit with old|AU
    · exact join.mpr (.inl ((test p k A hp nk pk).mpr old))
    exact join.mpr (.inr AU)
  refine ⟨T,⟨prev.1,?_⟩,nT,?_⟩
  · intro t ht
    refine (prev.2 t ht).trans ⟨?_,?_⟩
    · intro all A hA hit
      exact all A hA ((abc_direct_hit_skip w ij skip).mp hit)
    intro all A hA hit
    exact all A hA (abc_direct_hit_up w ij hit)
  intro p k A hp nk pk
  exact (test p k A hp nk pk).trans (abc_direct_hit_skip w ij skip).symm

#print axioms abc_direct_union
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
