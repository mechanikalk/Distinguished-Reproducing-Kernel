import AbcLayerPower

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

variable {V W Y : X}

/-- A prime in b must exceed V. Its (n+1)st power in the first
    input requires its (2n+1)st power in a selected height, which
    is impossible through the cutoff V^(2n+1). -/
theorem abc_layer_prefix (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (hV : rc_count Q e o V) (hY : rc_count Q e o Y)
    (hn : rc_count Q e o n) (ns : IntrinsicSum Q n e s) (nn : IntrinsicSum Q n n t)
    (tu : IntrinsicSum Q t e u) (Vu : rpow_at Q e o V u W) (YW : Within Q e o Y W)
    (first : AbcFirstInput Q e o j Y x) (hb : rc_count Q e o b)
    (bs : rpow_at Q e o b s a) (ax : CountDvd Q e o a x)
    (good : ∀ p, CountPrime Q e o p → CountDvd Q e o p b → CongruentCount Q e o V p e) :
    SameRow Q b e := by
  have nb : ¬ SameRow Q b o := by
    obtain ⟨_,_,bn,_⟩ := rpow_total w (cd_axis w hb) hn
    obtain ⟨_,_,mul⟩ := ax
    intro bo
    have ao := (am_zero w ((rpow_step w bn ns).mp bs)).mpr (.inl bo)
    exact first.2.1 ((am_zero w mul).mpr (.inl ao))
  refine (hs_row_cases w b e).resolve_right ?_
  intro ne
  obtain ⟨p,hp,pb⟩ := count_prime_factor w hb nb ne
  have pe := good p hp pb
  have Vp := abc_ray_above w hV hp pe
  have nV : ¬ SameRow Q V o := by
    obtain ⟨_,_,_,div,_⟩ := pe
    obtain ⟨g,hg,ng,rg⟩ := div.2.2.1
    exact abc_add_live w hg div.2.1 ng (an_swap w rg)
  obtain ⟨A,ps,_⟩ := abc_power w hp.1 hp.2.1 (rc_succ hn ns)
  obtain ⟨B,pu,hB,_⟩ := abc_power w hp.1 hp.2.1 (rpow_count Vu)
  have Ax := cd_trans w (abc_dvd_power w pb ps bs) ax
  obtain ⟨c,_,cY,pick,Bc⟩ := (abc_layer_power w hj hY first hp hn ns nn tu ps pu).mp Ax
  obtain ⟨_,_,_,_,_,_,_,point,_⟩ := (abc_common_height w).mp pick
  have BY := within_trans w (divisor_within w hB (abc_positive w point).2.1 Bc) cY
  have WB := abc_power_strict w hV nV hp.1 hp.2.1 Vp (roc_live w (count_add w hn hn nn) tu) Vu pu
  exact read_no_back w WB (within_trans w BY YW)

#print axioms abc_layer_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
