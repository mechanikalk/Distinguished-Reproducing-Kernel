import BQtSame
import BQtCompare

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

/-- All pairs of adjacent readings work on the same tail, with the
    multiplier and correction fixed by their grid positions. -/
def BQtAccuracy (Q : X → X → Prop) (e o : X) (H : X → X → Prop) : Prop :=
  ∀ l i, rc_count Q e o l → IntrinsicSum Q l l i →
    ∃ f, rc_count Q e o f ∧ ∀ c j p q a b n m, ¬ SameRow Q c o → Within Q e o f c →
      IntrinsicSum Q c e j → rc_count Q e o p → ¬ SameRow Q p o →
      rc_count Q e o q → ¬ SameRow Q q o → rc_count Q e o n → rc_count Q e o m →
      CountDivision Q e o p n c a → CountDivision Q e o q m j b →
      (∃ k d z, BQtMix Q e o H p q a b n m k d z) ∧
      ∀ k d z, BQtMix Q e o H p q a b n m k d z →
        rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o d ∧ Within Q e o d k ∧
        ∀ x r, BOTotal Q e o H c x → H j r →
          ∃ y h, am_mul Q e o k x y ∧ am_mul Q e o d r h ∧ IntrinsicSum Q y h z ∧
            BEBox Q e o i k c h ∧
            (BEBox Q e o i e c x → BEBox Q e o l k c z) ∧
            (BEBox Q e o i k c z → BEBox Q e o l e c x)

theorem bqt_accuracy (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i H) : BQtAccuracy Q e o H := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  intro l i' hl ll
  obtain ⟨f',hf,late⟩ := bqt_error w hA hB mask nh path (count_add w hl hl ll)
  refine ⟨f',hf,?_⟩
  intro c j p q a b n m nc fc cj hp np hq nq hn hm left right
  have hc := left.1
  have nj := roc_live w hc cj
  obtain ⟨x,total⟩ := (bo_sum_data w (bo_sum_data w data)).1 c hc nc
  obtain ⟨r,hit⟩ := data.1 j right.1 nj
  obtain ⟨k,d,z,y,h',mix,hk,nk,hd,⟨a',ha,da⟩,kx,dr,yh⟩ :=
    bqt_mix w data hp np hq nq hn hm nc cj left right total hit
  refine ⟨⟨k,d,z,mix⟩,?_⟩
  intro k' d' z' read
  obtain ⟨kk,dd,zz⟩ := bqt_same w data hp np hq nq hn hm mix read
  have hk' := count_move w hk kk
  have hd' := count_move w hd dd
  have nk' : ¬ SameRow Q k' o := fun ko => nk (am_trans kk ko)
  have dk : Within Q e o d' k' := ⟨a',ha,(ag_rows w dd am_refl kk).mp da⟩
  refine ⟨hk',nk',hd',dk,?_⟩
  intro x' r' sum value
  have xx := (bo_sum_data w (bo_sum_data w data)).2.2 c c x x' hc nc am_refl total sum
  have rr := data.2.2 j j r r' right.1 nj am_refl hit value
  have ky := am_move w kx kk xx am_refl
  have dh := am_move w dr dd rr am_refl
  have yz := (ag_rows w am_refl am_refl zz).mp yh
  have err := be_more w hc dk (be_times w (be_self w hd') dh (am_one_right w (cd_axis w hd'))
    (late c j r' hc nc fc cj value))
  exact ⟨y,h',ky,dh,yz,err,bqt_compare w hl ll hc hk' nk'
    (bo_signed w (bo_sum_data w data) sum)
    (whole_mul w (.inl hd') (data.2.1 j r' right.1 nj value) dh) ky yz err⟩

#print axioms BQtAccuracy
#print axioms bqt_accuracy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
