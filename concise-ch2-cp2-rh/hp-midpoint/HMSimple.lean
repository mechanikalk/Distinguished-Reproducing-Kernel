import HMSignal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

/-- The input and the second candidate suffice to determine the
    scaled comparison, including the response slot. -/
theorem hm_scaled (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ru : HTValid Q e U) (ry : HTValid Q e Y)
    (first : HMRead Q e o F a U Y U) (second : HMRead Q e o F a U Y Y)
    (ab : am_mul Q e o a U.1.1 b) (ac : am_mul Q e o a U.2.1 c) :
    HKSame Q e o I Y ((b,U.1.2),(c,U.2.2)) := by
  let B := ((b,U.1.2),(c,U.2.2))
  have rb : HTValid Q e B := ⟨am_closed w ab ru.1,am_closed w ac ru.2⟩
  obtain ⟨_,uu⟩ := ht_pair_total w idx ru ru
  obtain ⟨_,yu⟩ := ht_pair_total w idx ry ru
  obtain ⟨_,bu⟩ := ht_pair_total w idx rb ru
  obtain ⟨_,uy⟩ := ht_pair_total w idx ru ry
  obtain ⟨_,ub⟩ := ht_pair_total w idx ru rb
  obtain ⟨_,yy⟩ := ht_pair_total w idx ry ry
  obtain ⟨_,bb⟩ := ht_pair_total w idx rb rb
  obtain ⟨_,yb⟩ := ht_pair_total w idx ry rb
  obtain ⟨_,by'⟩ := ht_pair_total w idx rb ry
  have one := am_congr w (first _ _ uu yu) (hk_scale w idx ab ac uu bu) am_refl am_refl
  have move := am_star_congr w (ht_pair_star w idx yu uy) (ht_pair_star w idx bu ub) one
  have two := am_congr w (second _ _ uy yy) (hk_scale w idx ab ac uy by') am_refl am_refl
  have three := am_congr w (hk_scale w idx ab ac uy by') (hk_scale w idx ab ac ub bb) am_refl move
  have four := am_star_congr w (ht_pair_star w idx bb bb) (ht_pair_star w idx by' yb) (am_rev three)
  exact hm_two_tests w idx yy bb yb by' two four

/-- Two eigenstates in this family at the same value differ by
    precisely one nonzero scalar row. No simplicity hypothesis. -/
theorem hm_simple (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N)
    (one : HMEigen Q e o F R (HMCore Q e o F R N) h U V)
    (two : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z) :
    ∃ u v a b c, HTPair Q e o F U N u ∧ HTPair Q e o F Y N v ∧
      ¬ SameRow Q u o ∧ ¬ SameRow Q v o ∧ ¬ SameRow Q a o ∧ am_mul Q e o a u v ∧
      am_mul Q e o a U.1.1 b ∧ am_mul Q e o a U.2.1 c ∧
      HKSame Q e o I Y ((b,U.1.2),(c,U.2.2)) ∧
      ∀ t, am_mul Q e o t u v → SameRow Q t a := by
  have ru := ho_valid one.1.1.1
  have ry := ho_valid two.1.1.1
  obtain ⟨u,un⟩ := ht_pair_total w idx ru (ho_valid seed)
  obtain ⟨v,yn⟩ := ht_pair_total w idx ry (ho_valid seed)
  have live := hm_detect w idx one un
  have live' := hm_detect w idx two yn
  obtain ⟨a,au⟩ := ap_divide w (ht_pair_axis w idx un) (ht_pair_axis w idx yn) live
  have all := hm_propagate w idx (hm_full w idx one) (hm_full w idx two) un yn au
  obtain ⟨b,ab,_⟩ := am_total w (ad_axis w au) U.1.1
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w au) U.2.1
  exact ⟨u,v,a,b,c,un,yn,live,live',fun ao => live' ((am_zero w au).mpr (.inl ao)),au,ab,ac,
    hm_scaled w idx ru ry (one.1.1.2 a U Y one.1.1.1 two.1.1.1 all)
      (two.1.1.2 a U Y one.1.1.1 two.1.1.1 all) ab ac,fun _ tu => ho_cancel w live tu au⟩

#print axioms hm_scaled
#print axioms hm_simple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
