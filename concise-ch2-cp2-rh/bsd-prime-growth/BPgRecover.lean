import BPgWitness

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

/-- Two complementary totals agree exactly when the unsplit layers agree.
    A composite k prime to p with G(k) nonzero makes both k and pk
    available for comparison. Cancel G(k) to recover the p entry. -/
theorem bpg_agree (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hE : Whole Q e o E) (hJ : Whole Q e o J) (other : BUMask Q e o E J g)
    (right : BORepeat Q e o (BUCoeff Q e o E J g) j H) (ht : rc_count Q e o t) :
    BOAgree Q e o (BPgRest Q e o t G) (BPgRest Q e o t H) ↔ BOAgree Q e o G H := by
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have dst := (bo_layer w (bu_reading w hE hJ other).1 right).2
  have test := bpg_rest w src dst ht
  refine ⟨?_,fun all => test.mpr (fun p x y hp np _ => all p x y hp np)⟩
  intro same p x y hp np px py
  rcases (bpg_test w ht).1 p hp np with keep|skip
  · have prime := keep.1
    obtain ⟨b,d,k,z,hb,nb,be,hd,nd,de,bd,miss,kz,nz⟩ :=
      bpg_witness w hA hB mask nh path prime
    have hk := count_mul w hb hd bd
    have nk := fun ko => ((am_zero w bd).mp ko).elim nb nd
    have ke : ¬ SameRow Q k e := fun eq => be (cd_antisymm w
      (cd_move w ⟨d,hd,bd⟩ am_refl eq) ⟨b,hb,am_one_left⟩)
    obtain ⟨a,c,ka,kc,ac⟩ := bpg_composite w src dst ht same hb nb be hd nd de bd
    have zc := am_trans (src.2.2 k k z a hk nk am_refl kz ka) ac
    obtain ⟨l,_,pk⟩ := cd_mul w hp hk
    obtain ⟨u,v,lu,lv,uv⟩ :=
      bpg_composite w src dst ht same hp np prime.2.2.1 hk nk ke pk
    have pow := rpow_one w (cd_axis w hp)
    have xu := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
      p e p k l x z u prime pow hk miss pk px kz lu
    have yv := bsp_factor w hE hJ ((bu_mask w hE hJ).2 g other).1 right
      p e p k l y c v prime pow hk miss pk py kc lv
    have axis := am_star_axis w (whole_real w (src.2.1 k z hk nk kz))
    exact (am_cancel w nz (aq_comm w xu axis)
      (aq_comm w (am_move w yv am_refl (am_rev zc) am_refl) axis)).mpr uv
  exact test.mp same p x y hp np skip px py

/-- Even across different equations, the complement fixes the original
    coefficient and depth. The coefficient at two is omitted in both. -/
theorem bpg_recover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hE : Whole Q e o E) (hJ : Whole Q e o J) (other : BUMask Q e o E J g)
    (right : BORepeat Q e o (BUCoeff Q e o E J g) j H) (ht : rc_count Q e o t) :
    BOAgree Q e o (BPgRest Q e o t G) (BPgRest Q e o t H) ↔
      SameRow Q i j ∧ BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g) := by
  have src := (bu_reading w hA hB mask).1
  have dst := (bu_reading w hE hJ other).1
  obtain ⟨_,⟨n,two,prime,hit⟩,_⟩ := (bu_mask w hA hB).2 h mask
  obtain ⟨_,⟨m,also,_,mg⟩,_⟩ := (bu_mask w hE hJ).2 g other
  have ng := cd_move w mg ((an_group w).single also two) am_refl
  have l : BUCoeff Q e o A B h n o := bu_at w prime (.inl ⟨hit,am_refl⟩) (am_null w)
  have r : BUCoeff Q e o E J g n o := bu_at w prime (.inl ⟨ng,am_refl⟩) (am_null w)
  exact (bpg_agree w hA hB mask nh path hE hJ other right ht).trans
    ((bo_total_iff w (bo_layer w src path).2 (bo_layer w dst right).2).symm.trans
      (bo_recover w two src dst (bu_start am_refl am_refl) l (bu_start am_refl am_refl) r path right))

#print axioms bpg_agree
#print axioms bpg_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
