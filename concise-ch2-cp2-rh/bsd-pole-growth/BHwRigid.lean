import BHwGap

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
variable {E₀ : X → Prop}

/-- Even allowing a different equation and depth, agreement of an
    actual layer with the cut requires every removed contribution to
    vanish. The original coefficient and depth are then recovered. -/
theorem bhw_rigid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hE : Whole Q e o E) (hJ : Whole Q e o J) (other : BUMask Q e o E J g)
    (right : BORepeat Q e o (BUCoeff Q e o E J g) j H) :
    BOAgree Q e o (BHwCut Q e o A B h d i G) H ↔
      SameRow Q i j ∧ BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g) ∧
      BOAgree Q e o G H ∧ ¬ BUIndependent Q e o A B e := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have dst := (bo_layer w (bu_reading w hE hJ other).1 right).2
  have cut := (bhw_rows w hA hB mask nh prime path).1
  constructor
  · intro eq
    have same := (bpg_rest w src dst hh).mpr (fun p x y hp np skip px py =>
      eq p x y hp np (.inr ⟨fun keep => skip keep.1,x,px,am_refl⟩) py)
    have gh := (bpg_agree w hA hB mask nh path hE hJ other right hh).mp same
    obtain ⟨ij,coeff⟩ := (bpg_recover w hA hB mask nh path hE hJ other right hh).mp same
    refine ⟨ij,coeff,gh,?_⟩
    intro ind
    have gc : BOAgree Q e o G (BHwCut Q e o A B h d i G) := by
      intro p x z hp np px pz
      obtain ⟨y,py⟩ := dst.1 p hp np
      exact am_trans (gh p x y hp np px py) (am_rev (eq p z y hp np pz py))
    obtain ⟨_,_,_,_,full,rest,diff⟩ := (bhw_rank w hA hB mask nh two prime path).2.mp ind
    have pass := (bo_div_iff w src cut).mpr gc
    have scan := (bo_sum_iff w (bo_repeat_data w src) (bo_repeat_data w cut)).mpr pass
    exact diff (bo_forward w (bo_sum_data w (bo_repeat_data w cut)) scan full rest)
  rintro ⟨_,_,gh,none⟩ p z y hp np pz py
  obtain ⟨x,px⟩ := src.1 p hp np
  obtain ⟨l,loss⟩ := (bhw_data w hA hB mask nh prime).1 p hp np
  have test := rc_induct (bhw_count loss) (fun a => SameRow Q a o ∨ ¬ SameRow Q a o)
    (fun _ ao => .inl ao) (fun _ _ ha _ ab => .inr (roc_live w ha ab))
  have lo := test.resolve_right (fun nl => none (bhw_first w hA hB two prime loss nl))
  have sum := (bhw_cut w hA hB mask nh prime path hp np px loss).mp pz
  exact am_trans (am_rev ((rc_add_zero w lo).mp sum)) (gh p x y hp np px py)

#print axioms bhw_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
