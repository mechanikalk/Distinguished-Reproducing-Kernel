import AbcTriCount
import AbcTriPowers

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

variable {A B E F H J L U V W Y Z : X}

/-- The same width and the same ceiling, chosen before R, pay
    for both the support R i and the possible summands through 2H. -/
theorem abc_tri_width (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e E) (hA : rc_count Q e o A) (nA : ¬ SameRow Q A o)
    (AJ : IntrinsicSum Q A e J) (hJ : am_mul Q e o h J m)
    (hB : rc_count Q e o B) (EB : Smaller Q e o E B)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (Bh : rpow_at Q e o B h H) (hY : rc_count Q e o Y)
    (YH : Within Q e o Y H) (HH : IntrinsicSum Q H H L)
    (hT : rc_count Q e o Z) (TY : Smaller Q e o Z Y)
    (all : ∀ b p, rc_count Q e o b → rpow_at Q e o b m p → Smaller Q e o Z p →
      ∀ a, rc_count Q e o a → (¬ SameRow Q a o) → Within Q e o a p →
        AbcSmoothCodes Q e o b (fun x => AbcSmooth Q e o a x ∧ Within Q e o x p))
    (hR : rc_count Q e o a) (nR : ¬ SameRow Q a o)
    (YA : rpow_at Q e o Y A b) (Rb : Within Q e o a b)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (iH : Within Q e o i H) (Ri : am_mul Q e o a i t) :
    AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o t x ∧ Within Q e o x L) := by
  have he := count_one w
  have nB := abc_digits_base_live w (abc_slot_split w hB he he two EB).1
  have hH := abc_power_count w hB Bh
  have nH := abc_power_live w hB nB Bh
  obtain ⟨d,HA,hd,_,_⟩ := abc_power w hH nH hA
  obtain ⟨p,hp,Hd⟩ := cd_mul w hH hd
  have HJ := rpow_succ HA AJ Hd
  have lower {x : X} (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
      Within Q e o e x := divisor_within w he nx ⟨x,hx,am_one_left⟩
  obtain ⟨u,hu,_,Eu⟩ := EB
  have BH := abc_index_power w hB nB (lower hh nh) (rpow_one w (cd_axis w hB)) Bh
  have Hdle := abc_index_power w hH nH (lower hA nA) (rpow_one w (cd_axis w hH)) HA
  have Ed := within_trans w (show Within Q e o E B from ⟨u,hu,Eu⟩) (within_trans w BH Hdle)
  have dH := aq_comm w Hd (cd_axis w hd)
  have Lp := abc_mul_mono w (rc_succ he two) hH Ed (abc_within_self w H) ((ri_double w two).mpr HH) dH
  have Yp := within_trans w YH (within_trans w (show Within Q e o H L from ⟨H,hH,HH⟩) Lp)
  have Tp := (abc_order w hp hT).resolve_left (fun pT => read_no_back w TY (within_trans w Yp pT))
  have tp := abc_mul_mono w hR hH (within_trans w Rb (abc_power_mono w hY hH YH YA HA)) iH Ri dH
  obtain ⟨S,cover,read⟩ := all B p hB (abc_power_iterate w Bh HJ hJ) Tp t
    (count_mul w hR hi Ri) (aq_live w Ri nR ni) tp
  exact ⟨S,fun x hit => cover x ⟨hit.1,within_trans w hit.2 Lp⟩,read⟩

/-- One cutoff works for every positive support through Y^A. At
    scale B the exponent of the width is mk+4 and that of the
    ceiling is 3m(k+1), with m=t+4 for any chosen positive t. -/
def AbcTriScale (Q : X → X → Prop) (e o k t A Y V : X) : Prop :=
  rc_count Q e o V ∧ (¬ SameRow Q V o) ∧
  (∃ x y, am_mul Q e o V V x ∧ am_mul Q e o x V y ∧ Smaller Q e o y Y) ∧
  (∃ E F m g a l n d h B H, IntrinsicSum Q e e E ∧ IntrinsicSum Q E E F ∧
    IntrinsicSum Q F t m ∧ am_mul Q e o m k g ∧ IntrinsicSum Q g F a ∧
    IntrinsicSum Q k e l ∧ am_mul Q e o m l n ∧ IntrinsicSum Q n n d ∧
    IntrinsicSum Q d n h ∧ rc_count Q e o B ∧ Smaller Q e o F B ∧
    rpow_at Q e o B a V ∧ rpow_at Q e o B h H ∧ Within Q e o Y H) ∧
  ∀ R b, rc_count Q e o R → (¬ SameRow Q R o) → rpow_at Q e o Y A b →
    Within Q e o R b → AbcTriCount Q e o R k Y V

#print axioms abc_tri_width
#print axioms AbcTriScale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
