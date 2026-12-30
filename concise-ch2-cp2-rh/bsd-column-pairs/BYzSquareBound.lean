import BYzPoint
import BYzBounds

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Remove the common factor p−1 from the charge inequality.
    The bound concerns the original coefficient at this prime. -/
theorem byz_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hB : Whole Q e o B)
    (mask : BUMask Q e o o B h) (keep : ¬ CountDvd Q e o p h)
    (ab : BUCoeff Q e o o B h p a) (aa : am_mul Q e o a a b)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (six : IntrinsicSum Q v v k) (ku : am_mul Q e o k u l)
    (lp : am_mul Q e o l p m) : Within Q e o b m := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨_,⟨i,ee,_,ih⟩,_⟩ := (bu_mask w ho hB).2 h mask
  have odd : ¬ CountDvd Q e o p u := fun pu =>
    keep (cd_trans w (cd_move w pu am_refl ((an_group w).single two ee)) ih)
  have ha := (bu_reading w ho hB mask).1.2.1 p a hp.1 hp.2.1 ab
  have hb := whole_square w ha aa
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  have hk := count_add w hv hv six
  have hl := count_mul w hk hu ku
  obtain ⟨t,ht,te⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nt : ¬ SameRow Q t o := fun to' =>
    hp.2.2.1 (am_rev ((rc_add_zero w to').mp (an_swap w te)))
  obtain ⟨i,hi,ut⟩ := cd_mul w hu ht
  obtain ⟨d,s,hd,di,energy,pd⟩ := byz_tight w hp two odd three te ut
  obtain ⟨r,_,tb⟩ := cd_mul w ht hb
  obtain ⟨z,_,ks⟩ := cd_mul w hk (count_mul w hp.1 hd pd)
  have rz := byz_paid w hp hB mask keep ab aa two three six energy ht te tb ks
  obtain ⟨y,hy,pi⟩ := cd_mul w hp.1 hi
  obtain ⟨x,_,ky⟩ := cd_mul w hk hy
  have zx := be_mono w hk (be_mono w hp.1 di pd pi) ks ky
  obtain ⟨j,hj,up⟩ := cd_mul w hu hp.1
  have tj := packet_commute w (aq_comm w up (cd_axis w hp.1))
    (aq_comm w ut (cd_axis w ht)) pi
  obtain ⟨q,_,kj⟩ := cd_mul w hk hj
  have qm := am_congr w (am_compose w ku up kj) lp am_refl am_refl
  have tm := am_move w (packet_commute w kj tj ky) am_refl qm am_refl
  exact be_order w ht nt hb (count_mul w hl hp.1 lp) tb tm (within_trans w rz zx)

#print axioms byz_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
