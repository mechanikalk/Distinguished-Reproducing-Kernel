import AbcLayerMove
import AbcFirstCoprime
import AbcFirstRoom
import AbcFirstEnvelope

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

variable {A B C H J K L R S T U V W Y Z : X}

/-- Test only the selected heights in the inclusive interval. -/
def AbcFirstBand (Q : X → X → Prop) (e o j u v x : X) : Prop :=
  ∀ c, rc_count Q e o c → Within Q e o u c → Within Q e o c v →
    AbcEarlyHeight Q e o j c → CountDvd Q e o c x

/-- Trace every prime of the forced product to a height on the
    outer branch. T can follow any property of the first summand
    and height preserved by that branch. -/
def AbcFirstSource (Q : X → X → Prop) (e o d a c B : X) : Prop :=
  ∀ T : X → X → Prop, T a c →
    (∀ i h y r s A C, T i h → IntrinsicSum Q i h y → am_mul Q e o y y C →
      am_mul Q e o i h r → am_mul Q e o d r s → am_mul Q e o d s A → T A C) →
    ∀ p, CountPrime Q e o p → CountDvd Q e o p B →
      ∃ k i b h, AbcFirstPoint Q e o d k i b h ∧ T i h ∧ CountDvd Q e o p h

/-- Start with the unit. Each multiplication uses a height
    of an actual point in the interval, coprime to the earlier
    product. Retain the rule for further inner squarings. -/
def AbcFirstProduct (Q : X → X → Prop) (e o d j u v B : X) : Prop :=
  ∀ T : X → Prop, T e →
    (∀ a b c r s, AbcFirstPoint Q e o d j a b c →
      Within Q e o u c → Within Q e o c v →
      rc_count Q e o r → (¬ SameRow Q r o) → CountCoprime Q e o r c →
      T r → am_mul Q e o c r s → T s) → T B

theorem abc_first_product_band (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (prod : AbcFirstProduct Q e o d j u v B)
    (X' : X) (hX : rc_count Q e o X') (all : AbcFirstBand Q e o j u v X') :
    CountDvd Q e o B X' := by
  refine prod (fun b => CountDvd Q e o b X') ⟨X',hX,am_one_left⟩ ?_
  intro a b c r s hit uc cv hr _ cop rd cr
  have pick := abc_first_pick w hj hit
  obtain ⟨_,_,_,point,_⟩ := hit
  have hc := (abc_positive w point).1
  exact crt_product_dvd w hr hc (aq_comm w cr (cd_axis w hr)) cop rd (all c hc uc cv pick)

/-- At one final index j and one degree p, every original failure
    forces its powered height and a divisor B of every common gap.
    Retaining coprimality to the first summand permits another step. -/
def AbcFirstGrowth (Q : X → X → Prop) (e o d t k j p m : X) : Prop :=
  (∀ a b c u, AbcFirstPoint Q e o d k a b c → rpow_at Q e o c p u →
    ∃ A B, AbcFirstPoint Q e o d j A B u) ∧
  ∀ a b c z u v, AbcFirstPoint Q e o d k a b c → rc_count Q e o z →
    (AbcFirstRoom Q e o c z ∨ AbcFirstEnvelope Q e o m a c z) → rpow_at Q e o c p u → rpow_at Q e o z p v →
    ∃ B W, rc_count Q e o B ∧ (¬ SameRow Q B o) ∧ CountCoprime Q e o a B ∧
      rpow_at Q e o u t W ∧ Within Q e o W B ∧ AbcFirstSource Q e o d a c B ∧
      AbcFirstProduct Q e o d j u v B

/-- Reading degree p twice as a sum gives exactly the p-th power
    of the square, with no change of output name. -/
theorem abc_first_double (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hp : rc_count Q e o p)
    (pp : IntrinsicSum Q p p q) (cc : am_mul Q e o c c C)
    (cq : rpow_at Q e o c q u) : rpow_at Q e o C p u := by
  obtain ⟨x,cp,_⟩ := abc_power w hc nc hp
  exact (rpow_product w cc cp cp).mpr ((rpow_add_iff w cp cp pp).mp cq)

/-- The inner branch supplies the selected height c^(2p).
    The outer branch puts c into the next first summand. Its
    forced divisor therefore shares no prime with c^(2p). -/
theorem abc_first_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : rc_count Q e o t)
    (ts : IntrinsicSum Q t e s) (kl : IntrinsicSum Q k e l) (lK : IntrinsicSum Q l k K)
    (hp : rc_count Q e o p) (pp : IntrinsicSum Q p p q)
    (hm : rc_count Q e o m) (dm : am_mul Q e o d m i) (di : am_mul Q e o d i h)
    (hn : IntrinsicSum Q h e n)
    (prev : AbcFirstGrowth Q e o d t K j p m) : AbcFirstGrowth Q e o d s k j q n := by
  have inner : ∀ a b c u, AbcFirstPoint Q e o d k a b c → rpow_at Q e o c q u →
      ∃ A B, AbcFirstPoint Q e o d j A B u := by
    intro a b c u hit cq
    obtain ⟨A,B,C,_,_,cc,_,_,_,next⟩ := (abc_first_branch w two kl lK hit).1
    obtain ⟨_,_,_,point,_⟩ := hit
    obtain ⟨hc,nc,_⟩ := abc_positive w point
    exact prev.1 A B C u next (abc_first_double w hc nc hp pp cc cq)
  refine ⟨inner,?_⟩
  intro a b c z u v hit hz room cq zq
  obtain ⟨i0,i1,sel⟩ := inner a b c u hit cq
  obtain ⟨A,B,C,y,r,R0,ay,yy,cA,aA,ar,dr,ds,_,next⟩ := (abc_first_branch w two kl lK hit).2
  have origin := hit
  obtain ⟨_,n,r,point,_⟩ := hit
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have ha := point.1
  have na := point.2.2.1
  have ab := point.2.2.2.2.2.1
  have ac : Within Q e o a c := ⟨b,point.2.1,ab⟩
  have h2 := rc_succ (count_one w) two
  have cn := rc_succ (count_mul w h2 (count_mul w h2 hm dm) di) hn
  have cz : Within Q e o c z := room.elim (abc_first_room_le w hc) (abc_first_env_le w ha cn)
  have nz : ¬ SameRow Q z o := fun zo => read_no_back w
    (show Smaller Q e o z c from ⟨c,hc,nc,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩) cz
  obtain ⟨Z,hZ,zz⟩ := cd_mul w hz hz
  have Zv := abc_first_double w hz nz hp pp zz zq
  have room' : AbcFirstRoom Q e o C Z ∨ AbcFirstEnvelope Q e o m A C Z :=
    room.elim (fun wide => .inl (abc_first_room w ha hc ac hz wide ay yy zz))
      (fun env => .inr (abc_first_envelope w two ha hc hz hm dm di hn env ar dr ds ay yy zz))
  have hy := count_add w ha hc ay
  have ny := abc_add_live w ha hc na ay
  have hC := count_mul w hy hy yy
  obtain ⟨U,CU,hU,_⟩ := abc_power w hC (aq_live w yy ny ny) hp
  obtain ⟨R,W,hR,nR,cop,Ut,WR,source,forced⟩ := prev.2 A B C Z U v next hZ room' CU Zv
  have hcR : CountCoprime Q e o c R := fun i hi ic => cop i hi (cd_trans w ic cA)
  have haR : CountCoprime Q e o a R := fun i hi ia => cop i hi (cd_trans w ia aA)
  have Rc : CountCoprime Q e o R c := fun i hi iR ic => hcR i hi ic iR
  have Ru := abc_first_power_coprime w nR hc Rc cq
  have au := abc_first_power_coprime w na hc
    (abc_support_coprime w ha point.2.1 ab point.2.2.2.2.1).1 cq
  have hu := abc_power_count w hc cq
  have nu := abc_power_live w hc nc cq
  obtain ⟨S,hS,uR⟩ := cd_mul w hu hR
  have aS := abc_first_product_coprime w na hu hR au haR uR
  obtain ⟨L,hL,cc⟩ := cd_mul w hc hc
  have cy : Within Q e o c y := ⟨a,ha,an_swap w ay⟩
  have uU := abc_power_mono w hL hC (abc_mul_mono w hc hy cy cy cc yy)
    (abc_first_double w hc nc hp pp cc cq) CU
  obtain ⟨Y,ut,hY,_⟩ := abc_power w hu nu ht
  obtain ⟨T,_,uY⟩ := cd_mul w hu hY
  have YR := within_trans w (abc_power_mono w hu hU uU ut Ut) WR
  refine ⟨S,T,hS,aq_live w uR nu nR,aS,rpow_succ ut ts uY,
    abc_mul_mono w hu hR (abc_within_self w u) YR uY uR,?_,?_⟩
  · intro G base step p' prime hit'
    rcases count_euclid w prime hu hR uR hit' with pu|pr
    · exact ⟨k,a,b,c,origin,base,abc_prime_of_power w prime hc cq pu⟩
    exact source G (step a c y _ R0 A C base ay yy ar dr ds) step p' prime pr
  intro G base step
  have uv := abc_power_mono w hc hz cz cq zq
  exact step i0 i1 u R S sel (abc_within_self w u) uv hR nR Ru
    (forced G base (fun a' b' c' r s hit' Uc => step a' b' c' r s hit' (within_trans w uU Uc))) uR

#print axioms AbcFirstBand
#print axioms AbcFirstSource
#print axioms AbcFirstProduct
#print axioms abc_first_product_band
#print axioms AbcFirstGrowth
#print axioms abc_first_double
#print axioms abc_first_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
