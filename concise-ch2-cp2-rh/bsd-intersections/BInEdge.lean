import BInLinear
import BInSplit
import BInCommute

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Read the prime edge on inputs that miss p. The multiplier a
    is the original reading at p, and i belongs to the second row. -/
def BInEdge (Q : X → X → Prop) (e o p a i : X) (G H : X → X → Prop) : Prop :=
  ∀ m n x y z, rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o p m n →
    G m x → H m y → G n z → BInLinear Q e o a i x y z

/-- A pass adds one copy of the full cofactor row. It also transports
    all earlier copies by the same proper divisor scan. -/
theorem bin_edge_step (w : rw_marked Q e o f M D P)
    (src : BOData Q e o G) (aux : BOData Q e o H)
    (hp : CountPrime Q e o p) (ra : Aligned Q e a)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (compat : SameRow Q i o ∨ BOAgree Q e o (BInPass Q e o H) (BODiv Q e o G))
    (edge : BInEdge Q e o p a i G H) :
    BInEdge Q e o p a j (BInPass Q e o G) (BODiv Q e o G) := by
  intro m n x y z hm pm pn mx my nz
  have nm := fun mo => pm (cd_zero w hp.1 mo)
  obtain ⟨v,mv⟩ := (bin_data w aux).1 m hm nm
  obtain ⟨r,line⟩ := (bin_data w (bb_pass_data w src hp.1 hp.2.1)).1 m hm nm
  obtain ⟨b,c,ab,ic,bc⟩ := bin_linear_pass w src aux hp ra hi edge hm pm mx mv line
  have yz := bin_split w src hp hm pm pn my line nz
  have iy : am_mul Q e o i y c := by
    rcases compat with io|ok
    · exact am_move w am_zero_left (am_rev io) am_refl (am_rev ((am_zero w ic).mpr (.inl io)))
    exact am_move w ic am_refl (ok m v y hm nm mv my) am_refl
  obtain ⟨d,jy,_⟩ := am_total w (cd_axis w (rc_succ hi ij)) y
  have cy := ad_right w (an_group w) ij iy am_one_left jy
  exact ⟨b,d,ab,jy,az_rotate w bc cy (an_swap w yz)⟩

/-- Iterating proper scans counts the possible positions of one
    fresh prime. The coefficient a can have either sign or be zero. -/
theorem bin_edge (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (hp : CountPrime Q e o p) (pa : F p a)
    (path : BInStack Q e o F i G) (ij : IntrinsicSum Q i e j) :
    BInEdge Q e o p a j (BInPass Q e o G) (BODiv Q e o G) := by
  have ra := am_star_axis w (whole_real w (data.2.1 p a hp.1 hp.2.1 pa))
  refine (path (fun l U => rc_count Q e o l ∧ BOData Q e o U ∧
    ∀ s, IntrinsicSum Q l e s → BInEdge Q e o p a s
      (BInPass Q e o U) (BODiv Q e o U)) ?_ ?_).2.2 j ij
  · intro l lo
    refine ⟨rc_null lo,data,fun _ ls =>
      bin_edge_step w data data hp ra (rc_null lo) ls (.inl lo) ?_⟩
    intro m n x y z hm pm pn mx _ nz
    exact ⟨z,o,fac p e p m n a x z hp (rpow_one w (cd_axis w hp.1)) hm pm pn pa mx nz,
      am_move w am_zero_left (am_rev lo) am_refl am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  rintro l s U ⟨hl,src,prev⟩ ls
  exact ⟨rc_succ hl ls,bin_data w src,fun _ st => bin_edge_step w (bin_data w src)
    (bo_repeat_data w src) hp ra (rc_succ hl ls) st (.inr (bin_commute w src)) (prev s ls)⟩

#print axioms BInEdge
#print axioms bin_edge_step
#print axioms bin_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
