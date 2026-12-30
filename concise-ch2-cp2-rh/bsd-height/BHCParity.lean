import BHCBase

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

variable {g h A B C E F G H J L N R S T U V W Y Z : X}

/-- For odd a the gap is odd. When a is even the first fourth
    power is divisible by eight, while 12b⁴ divided by four is odd.
    Thus in that case the gap is four times an odd count. -/
theorem bhc_parity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (form : BHForm Q e o q a b A B C) (num : BHNum Q e o k A B N) :
    (¬ CountDvd Q e o n N) ∨ (CountDvd Q e o n a ∧
      ∃ z, rc_count Q e o z ∧ am_mul Q e o j z N ∧ ¬ CountDvd Q e o n z) := by
  obtain ⟨ha,hb,_,_,_,cop,aa,bb,_⟩ := form
  obtain ⟨S,R,Z,AA,BB,kR,gap⟩ := num
  have one := count_one w
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have hn : CountPrime Q e o n :=
    ⟨rc_succ one two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two zero ne),
      fun _ _ hx hy => factor_two w hx hy two⟩
  have hq := count_add w one hn.1 en
  have hj := count_mul w hn.1 hn.1 nn
  have hA := count_mul w ha ha aa
  have hB := count_mul w hb hb bb
  have hS := count_mul w hA hA AA
  have hR := count_mul w hB hB BB
  obtain ⟨T,hT,qR⟩ := cd_mul w hq hR
  have jT := bhc_assoc w (aq_comm w qj (cd_axis w hj)) qR kR
  have hZ := count_mul w hj hT jT
  rcases cd_decide w hn.1 ha with na|odd
  · refine .inr ⟨na,?_⟩
    have nb : ¬ CountDvd Q e o n b := fun div => hn.2.2.1 (cop n hn.1 na div)
    have nq : ¬ CountDvd Q e o n q := fun div => bp_odd_one w hn
      (bhc_signed (cd_diff w hn.1 one (cd_self w hn.1) div (an_swap w en)))
    obtain ⟨x,hx,jx⟩ := bhc_lift w nn aa (bhc_signed na)
    obtain ⟨y,hy,xA⟩ := cd_mul w hx hA
    have jy := bhc_assoc w jx xA AA
    have ny := cd_trans w ((bhc_square w hn ha aa).mpr na)
      (show CountDvd Q e o A y from ⟨x,hx,aq_comm w xA (cd_axis w hA)⟩)
    obtain ⟨z,hz,jz⟩ := bhc_gap_dvd w hj gap ⟨y,hy,jy⟩ ⟨T,hT,jT⟩
    refine ⟨z,hz,jz,?_⟩
    intro nz
    obtain ⟨v,hv,jn⟩ := cd_mul w hj hn.1
    have lift : ∀ {u r}, am_mul Q e o j u r → CountDvd Q e o n u → CountDvd Q e o v r := by
      rintro u r ju ⟨i,hi,ni⟩
      exact ⟨i,hi,am_compose w jn ni ju⟩
    have vZ := (bhc_gap w hS hZ hv gap (lift jz nz)).mp (lift jy ny)
    have nT := bhc_unscale w (aq_live w nn hn.2.1 hn.2.1) hn.1 jn jT vZ
    have nR := (count_euclid w hn hq hR qR nT).resolve_left nq
    exact nb ((bhc_square w hn hb bb).mp ((bhc_square w hn hB BB).mp nR))
  refine .inl ?_
  intro nN
  have nZ := cd_trans w (show CountDvd Q e o n j from ⟨n,hn.1,nn⟩)
    (show CountDvd Q e o j Z from ⟨T,hT,jT⟩)
  have nS := (bhc_gap w hS hZ hn.1 gap nN).mpr nZ
  exact odd ((bhc_square w hn ha aa).mp ((bhc_square w hn hA AA).mp nS))

#print axioms bhc_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
