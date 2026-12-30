import BCvFirst
import BCvRoom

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

/-- Leave one unit after paying for the entire depth in the prime
    comparison. This bounds every power of the same prime, including
    the first reading after all the divisor passes. -/
theorem bcv_powers (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p => BGrPower Q e o p G ∧
      ∃ r, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ ∀ x, G p x → Box Q e o x r) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have hi := (bo_layer w src path).1
  obtain ⟨d,s,hd,_,ds,save⟩ := bcv_saving w hA hB mask nh
  have room := bcv_room w src hd ds save hi
  refine bv_map (bv_join w (bv_keep hh nh) room) ?_
  rintro p hp ⟨keep,b,r,hb,br,ri,box⟩
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  have bound := box a pa
  obtain ⟨t,bi⟩ := (an_group w).reversible.toProbeSum.total b i
  refine ⟨bgr_middle w hA hB hh hp keep pa path hb br ri bound,t,
    count_add w hb hi bi,bp_swap w br ri bi,?_⟩
  intro x px
  exact be_plus w bound (be_self w hi)
    (bo_prime w src (bu_start am_refl am_refl) path hp pa px) bi

/-- A linear bound on the whole row, without selecting a point. -/
theorem bcv_linear (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_data w (bu_law w hA hB hh)) path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  obtain ⟨c,hc,nc,localBox⟩ := bgr_local w hA hB hh path
  exact bgr_global w data one fac hc nc localBox
    (bv_map (bcv_powers w hA hB mask nh path) (fun _ _ both => both.1))

#print axioms bcv_powers
#print axioms bcv_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
