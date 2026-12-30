import AbcDirectMirror
import AbcDirectLow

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

variable {M' S U N V B A : X}

/-- When q exceeds Ns, the repeated part of q exceeds N. The
    comparison of the two radicals forces cU to exceed Nr as well. -/
theorem abc_direct_high (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (other : AbcPoint Q e o a c q m s)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d b)
    (data : AbcDirectData Q e o a b c d x y z M' S q U)
    (hN : rc_count Q e o N) (Ns : am_mul Q e o N s A)
    (big : Smaller Q e o A q) (cU : am_mul Q e o c U V) (Nr : am_mul Q e o N r B) :
    Smaller Q e o N U ∧ Smaller Q e o B V := by
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨hq,_,_,_,hs,ns,_⟩ := abc_positive w other
  have hU := data.1.2.2.2.1
  constructor
  · obtain ⟨G,rad,_,GU⟩ := (abc_direct_reading w base (abc_leg_two_prime w two) odd data).2.1
    obtain ⟨t,ac,tq⟩ := other.2.2.2.2.2.2.1
    have qm : CountDvd Q e o q m := ⟨t,count_mul w base.1 hc ac,aq_comm w tq (cd_axis w hq)⟩
    have Gs := divisor_within w rad.1 ns (abc_divisor_radical w qm rad other.2.2.2.2.2.2.2)
    exact (abc_order w hU hN).resolve_left fun UN =>
      read_no_back w big (abc_mul_mono w hU hs UN Gs (aq_comm w GU (cd_axis w hU)) Ns)
  have hA := count_mul w hN hs Ns
  have hV := count_mul w hc hU cU
  obtain ⟨Z,_,rA⟩ := cd_mul w hr hA
  obtain ⟨R,_,rq⟩ := cd_mul w hr hq
  obtain ⟨W,_,sV⟩ := cd_mul w hs hV
  have ZR := (abc_dilate w hA hq hr nr rA rq).mp big
  have RW := abc_direct_mirror w base other two odd data V R W cU rq sV
  have sB := raq_cross w (aq_comm w Nr (cd_axis w hr)) (aq_comm w Ns (cd_axis w hs)) rA
  exact (abc_order w hV (count_mul w hN hr Nr)).resolve_left fun VB =>
    read_no_back w ZR (within_trans w RW (abc_mul_mono w hs (count_mul w hN hr Nr)
      (abc_within_self w s) VB sV sB))

/-- The proposed bound on the ordered difference of squares gives
    the original estimate for the sum q with no coefficient loss. -/
theorem abc_direct_convert (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (other : AbcPoint Q e o a c q m s)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d b)
    (data : AbcDirectData Q e o a b c d x y z M' S q U)
    (kl : IntrinsicSum Q k e l) (hl : rc_count Q e o l)
    (check : AbcDirectCheck Q e o c r l U) :
    AbcEstimate Q e o q s k e := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w base
  obtain ⟨hq,nq,_,_,hs,_⟩ := abc_positive w other
  obtain ⟨V,hV,cU⟩ := cd_mul w hc data.1.2.2.2.1
  obtain ⟨R,_,rq⟩ := cd_mul w hr hq
  obtain ⟨W,_,sV⟩ := cd_mul w hs hV
  have RW := abc_direct_mirror w base other two odd data V R W cU rq sV
  obtain ⟨F,_,Vl,_⟩ := rpow_total w (cd_axis w hV) hl
  obtain ⟨G,rl,hG,_⟩ := abc_power w hr nr hl
  obtain ⟨Y,_,Gc⟩ := cd_mul w hG hc
  obtain ⟨Z,_,Gq⟩ := cd_mul w hG hq
  have cq : Within Q e o c q := ⟨a,base.1,an_swap w other.2.2.2.2.2.1⟩
  exact abc_fold_exchange_back w hq nq hs hr nr hV sV rq RW kl Vl rl Gq
    (within_trans w (check V F G Y cU Vl rl Gc) (abc_mul_mono w hG hq
      (abc_within_self w G) cq Gc Gq))

#print axioms abc_direct_high
#print axioms abc_direct_convert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
