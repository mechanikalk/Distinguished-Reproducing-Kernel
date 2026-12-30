import BWsIterate
import BWsStep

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

/-- Across i divisor passes the loss in the lower comparison
    is at most i out of k. All powers share the same cut. -/
theorem bws_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Within Q e o k p)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (hn : rc_count Q e o n) (nl : ¬ SameRow Q l o) (nk : ¬ SameRow Q k o)
    (hd : rc_count Q e o d) (di : IntrinsicSum Q d i k)
    (first : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t F)) l) o n x)
    (last : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n y)
    (kx : am_mul Q e o k x u) (dy : am_mul Q e o d y v) : Within Q e o v u := by
  refine (path (fun i H => rc_count Q e o i ∧ BOData Q e o H ∧ H e e ∧
    ∀ d y v, rc_count Q e o d → IntrinsicSum Q d i k →
      BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t H)) l) o n y →
      am_mul Q e o d y v → Within Q e o v u) ?_ ?_).2.2.2 d y v hd di last dy
  · intro i io
    refine ⟨rc_null io,data,one,?_⟩
    intro d y v _ di last dy
    have src := bnp_only w (bsp_rough_data w data ht nt)
    have same : BOAgree Q e o (BNpOnly Q e o (BSpRough Q e o t F))
        (BNpOnly Q e o (BSpRough Q e o t F)) :=
      fun j _ _ hj nj => src.2.2 j j _ _ hj nj am_refl
    have out := bnp_part w (bnp_flip w src) hl
    have yx := bo_prefix w am_refl (fun a b c d ha na _ ab => out.2.2 a b c d ha na ab)
      (bws_charge w src same hn hl nl cover last)
      (bws_charge w src same hn hl nl cover first) am_refl
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_congr w dy kx ((rc_add_zero w io).mp di) yx)⟩
  rintro i a H ⟨hi,src,unit,ih⟩ ia
  refine ⟨rc_succ hi ia,bo_repeat_data w src,
    bo_initial w (cd_self w (count_one w)) unit,?_⟩
  intro d z t' hd da cost dz
  obtain ⟨j,di⟩ := (an_group w).reversible.toProbeSum.total d i
  obtain ⟨h,de⟩ := (an_group w).reversible.toProbeSum.total d e
  have je := (rc_add_step w ia di).mp da
  have hi' := an_swap w (az_rotate w (an_swap w di) de je)
  obtain ⟨y,mid⟩ := ba_supply w (bnp_only w (bsp_rough_data w src ht nt)) hn hl cover
  have hy := ba_count w mid
  have hz := ba_count w cost
  obtain ⟨v,_,hy'⟩ := cd_mul w (rc_succ hd de) hy
  obtain ⟨r,_,ky⟩ := cd_mul w hk hy
  obtain ⟨s,_,jz⟩ := cd_mul w (count_add w hd hi di) hz
  exact bws_iterate w hi hd di je de hk nk (ba_count w first) hy hz kx hy' ky jz dz
    (ih h y v (rc_succ hd de) hi' mid hy')
    (bws_step w src unit ht nt hk big hl cover hn nl je mid cost ky jz)

#print axioms bws_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
