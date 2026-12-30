import BExCut
import BExFind
import BExSigned
import BExSearch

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

/-- At one fixed cut, a single late square test after a divisor pass
    forces a power excess on the original double totals. The threshold
    can be chosen before both the exponent and the power budget. -/
theorem bex_force (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mass : BOScan Q e o (BCnPart Q e o G m) o r v)
    (hj : Whole Q e o j) (jv : am_mul Q e o j v x)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (fm : am_mul Q e o q m y) (xy : IntrinsicSum Q x y z) (low : Within Q e o z o) :
    ∃ B, rc_count Q e o B ∧ ∀ n u t s h, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o B n → BOTotal Q e o (BODiv Q e o G) n u →
      am_mul Q e o j u t → am_mul Q e o n n s → IntrinsicSum Q t s h → Within Q e o o h →
      ∀ l k b g c a, rc_count Q e o l → IntrinsicSum Q l e k → IntrinsicSum Q l k b →
        rpow_at Q e o k k g → rc_count Q e o c → am_mul Q e o g c a → Within Q e o a r →
        BExHit Q e o G r j c k b := by
  obtain ⟨H,out,cut⟩ := brv_cut w data hr
  obtain ⟨R,rest,tail⟩ := brv_tail w data hr
  obtain ⟨B,hB,late⟩ := bex_cut w data out hr cut hm nm mass hj jv two four fm xy low
  refine ⟨B,hB,?_⟩
  intro n u t s b₁ hn nn bn total ju sq ts ob l k b g c a hl lk sum kg hc gc ar
  obtain ⟨L,left⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w out)) (rc_null am_refl) hn
  obtain ⟨T,right⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w rest)) (rc_null am_refl) hn
  have pair := brv_pair w data out rest hr cut tail left right total
  have axis := am_star_axis w (whole_real w hj)
  obtain ⟨Y,jL,_⟩ := am_total w axis L
  obtain ⟨Z,jT,_⟩ := am_total w axis T
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,ss⟩ := plus s s
  obtain ⟨h,Yd⟩ := plus Y d
  have high := bex_excess w (whole_mul w hj
    (bo_signed w (bo_sum_data w (bo_repeat_data w rest)) right) jT) (count_mul w hn hn sq)
    (ag_distrib w pair jL jT ju) ss Yd (late n L Y s d h hn nn bn left jL sq ss Yd) ts ob
  refine bex_restore w data tail
    (bex_find w rest hj hc hl lk sum kg gc hr ar ?_ hn right jT sq high)
  intro i y hi ir iy
  obtain ⟨x,ix⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hi
  exact (tail i x y hi ix iy).1 ir

/-- Each signed comparison holds arbitrarily late. Different
    magnifications and different signs can use different endpoints. -/
def BExRecur (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ j c, Whole Q e o j → rc_count Q e o c → BExAbove Q e o G j c

theorem bex_follow (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (recur : BExRecur Q e o (BODiv Q e o G))
    (hr : rc_count Q e o r) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mass : BOScan Q e o (BCnPart Q e o G m) o r v)
    (hj : Whole Q e o j) (jv : am_mul Q e o j v x)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (fm : am_mul Q e o q m y) (xy : IntrinsicSum Q x y z) (low : Within Q e o z o) :
    ∀ l k b g c a, rc_count Q e o l → IntrinsicSum Q l e k → IntrinsicSum Q l k b →
        rpow_at Q e o k k g → rc_count Q e o c → am_mul Q e o g c a → Within Q e o a r →
        BExHit Q e o G r j c k b := by
  obtain ⟨B,hB,force⟩ := bex_force w data hr hm nm mass hj jv two four fm xy low
  obtain ⟨n,u,t,s,h,hn,nn,⟨d,hd,_,Bd⟩,total,ju,sq,ts,oh⟩ := recur j B hj hB
  exact force n u t s h hn nn ⟨d,hd,Bd⟩ total ju sq ts oh

#print axioms bex_force
#print axioms BExRecur
#print axioms bex_follow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
