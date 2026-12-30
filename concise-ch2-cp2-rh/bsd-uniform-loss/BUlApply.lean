import BUlBound
import BUlDown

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

theorem bul_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (width : BUlWidth Q e o i q)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dy : G d y) (neg : Smaller Q e o y o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (cut : BUlAt Q e o h d q l t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (tm : Within Q e o t m)
    (loss : BClLoss Q e o G m u v c) (lm : am_mul Q e o l m k) :
    Within Q e o k c := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨hq,_,slots⟩ := bul_layer w hA hB mask path width
  obtain ⟨b,s,a,x,z,n,r,prod,bs,dl,aa,sx,pow,nr,dr⟩ := cut
  have hb := count_mul w hh hd prod
  have ha := count_mul w hd hl dl
  have hx := count_add w ha ha aa
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have nx := aq_live w ((ri_double w two).mpr aa) (ri_two_live w two) (aq_live w dl nd nl)
  have hn := bmo_count w (count_mul w (rc_succ hb bs) hx sx) pow
  have nn := bmo_live w (aq_live w sx (roc_live w hb bs) nx) pow
  exact bul_rate w hA hB mask path hd nd dy neg hl hn nn dl aa
    (fun _ => bul_pack w data one (bsp_factor w hA hB hh path) hq slots hh nh hd nd
      prod bs hx sx pow) nr dr hm nm tm loss lm

#print axioms bul_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
