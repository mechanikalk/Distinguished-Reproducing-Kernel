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

/-- If three divided a, it would divide both U and C. Their squares
    would then force nine to divide 3b⁴, contradicting coprimality. -/
theorem bhc_three (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (form : BHForm Q e o q a b A B C) :
    ¬ CountDvd Q e o q a := by
  obtain ⟨ha,hb,hC,_,_,cop,aa,bb,F,U,V,R,T,H,qB,FU,UU,BB,qR,VT,CC⟩ := form
  intro qa
  have hB := count_mul w hb hb bb
  have hR := count_mul w hB hB BB
  have qA := (bhc_square w hq ha aa).mpr qa
  have qU := bp_even_diff w (bhc_signed qA) ⟨B,.inl hB,qB⟩ (an_swap w FU)
  obtain ⟨j,hj,qq⟩ := cd_mul w hq.1 hq.1
  have jV := bhc_lift w qq UU qU
  have qV := cd_trans w (show CountDvd Q e o q j from ⟨q,hq.1,qq⟩) jV
  have qC := (bhc_square w hq hC CC).mp (cd_add w qV ⟨R,hR,qR⟩ VT)
  have jH := bhc_lift w qq CC (bhc_signed qC)
  have jT := cd_diff w hj (count_mul w hq.1 hR qR) jV jH VT
  have qr := bhc_unscale w hq.2.1 hq.1 qq qR jT
  have qb := (bhc_square w hq hb bb).mp ((bhc_square w hq hB BB).mp qr)
  exact hq.2.2.1 (cop q hq.1 qa qb)

/-- With F = 3B and F + U = A, the square gap gives
    A² + C² = 12B² + 2UA. Keep U signed throughout. -/
theorem bhc_trace (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (qB : am_mul Q e o q B F) (FU : IntrinsicSum Q F U A)
    (UU : am_mul Q e o U U V) (BB : am_mul Q e o B B R)
    (qR : am_mul Q e o q R T) (VT : IntrinsicSum Q V T H)
    (AA : am_mul Q e o A A S) (kR : am_mul Q e o k R Z) :
    ∃ L G W, am_mul Q e o U A L ∧ am_mul Q e o n L G ∧
      IntrinsicSum Q S H W ∧ IntrinsicSum Q Z G W := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ej := az_rotate w two en ((ri_double w two).mp nn)
  have jq := aq_comm w qj (am_closed w nn (ad_axis w nn))
  obtain ⟨Y,qT,_⟩ := am_total w (ad_axis w qj) T
  have FB := am_compose w qB BB qR
  have FF := am_compose w qB (aq_comm w FB (ad_axis w BB)) qT
  have TY := ad_right w grp ej am_one_left qT (bhc_assoc w jq qR kR)
  obtain ⟨L,UA,_⟩ := am_total w (ad_axis w UU) A
  obtain ⟨G,LL⟩ := plus L L
  obtain ⟨i,SV⟩ := plus S V
  obtain ⟨W,iT⟩ := plus i T
  have YG := bf_norm_diff w AA UU (an_swap w FU) FF UA LL SV
  exact ⟨L,G,W,UA,(ri_double w two).mpr LL,az_rotate w SV VT iT,
    bp_swap w YG iT (an_swap w TY)⟩

/-- A prime dividing the gap and C divides 2UA. The two possible
    orders of the gap lead to the same signed divisibility test. -/
theorem bhc_cross (w : rw_marked Q e o f M D P)
    (gap : BHGap Q e o S Z N) (SH : IntrinsicSum Q S H W)
    (ZG : IntrinsicSum Q Z G W) (pN : CountDvd Q e o p N)
    (pH : CountDvd Q e o p H) : BPEven Q e o p G := by
  rcases gap.2 with sz|zs
  · exact bp_even_diff w (bhc_signed pH) (bhc_signed pN) (az_difference w ZG SH sz)
  exact bhc_signed (cd_add w pH pN (az_difference w SH ZG zs))

#print axioms bhc_three
#print axioms bhc_trace
#print axioms bhc_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
