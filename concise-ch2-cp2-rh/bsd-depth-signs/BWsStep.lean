import BWsCharge
import BWsMap
import BWsPack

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

/-- At any covered endpoint, if all surviving primes are at
    least k = j+1, then j times the new weight is at most k
    times the preceding weight. No fading hypothesis enters. -/
theorem bws_step (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Within Q e o k p)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (hn : rc_count Q e o n) (nl : ¬ SameRow Q l o)
    (jk : IntrinsicSum Q j e k)
    (first : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t F)) l) o n x)
    (next : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o F))) l) o n y)
    (kx : am_mul Q e o k x u) (jy : am_mul Q e o j y v) : Within Q e o v u := by
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have left := bws_charge w src (fun d _ _ hd nd => src.2.2 d d _ _ hd nd am_refl)
    hn hl nl cover first
  have right := bws_charge w dst (fun d _ _ hd nd => dst.2.2 d d _ _ hd nd am_refl)
    hn hl nl cover next
  have out := bnp_part w (bnp_flip w dst) hl
  obtain ⟨z,_,ky⟩ := cd_mul w hk (ba_count w next)
  obtain ⟨r,uy⟩ := (an_group w).reversible.toProbeSum.total u y
  exact be_skip w (ad_right w (an_group w) jk jy am_one_left ky) uy
    (bws_pack w (R := BWsNext Q e o) (bnp_part w (bnp_flip w src) hl) out out
      (fun _ _ _ _ => bnp_count w) hk left right right
      (fun _ _ _ => bws_map w data one ht nt hk big hl cover)
      (fun _ _ _ _ => bws_inj w) kx ky uy)

#print axioms bws_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
