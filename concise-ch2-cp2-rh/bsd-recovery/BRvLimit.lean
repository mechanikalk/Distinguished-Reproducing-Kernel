import BRvScan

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

/-- A uniform estimate valid even at the earliest endpoint. The
    threshold for zero totals can be any r ≥ k^k c. -/
theorem brv_limit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (kg : rpow_at Q e o k k g) (gc : am_mul Q e o g c a)
    (hr : rc_count Q e o r) (ar : Within Q e o a r)
    (blank : ∀ i y, rc_count Q e o i → Within Q e o i r → BOTotal Q e o F i y → SameRow Q y o)
    (hn : rc_count Q e o n) (low : ¬ BMoHigh Q e o F o n j c k b)
    (total : BOTotal Q e o (BODiv Q e o F) n v) (jv : am_mul Q e o j v x)
    (sq : am_mul Q e o n n s) : Within Q e o x s := by
  have hk := rc_succ hl lk
  have hg := bmo_count w hk kg
  have ha := count_mul w hg hc gc
  obtain ⟨p,np,hp⟩ := bmo_pow w hn (count_add w hl hk sum)
  obtain ⟨h,hh,cp⟩ := cd_mul w hc hp
  obtain ⟨d,_,gh⟩ := cd_mul w hg hh
  obtain ⟨u,read⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hn
  have ju := am_move w jv am_refl (bk_transfer w data hn total read) am_refl
  obtain ⟨q,t,y,hq,_,rq,tn,qd,cap⟩ := brv_scan w data hj hc hl lk sum hr hn blank low np cp kg gh read ju
  obtain ⟨i,_,aq⟩ := cd_mul w ha hq
  have it := be_mono w hq ar (aq_comm w aq (cd_axis w hq)) (aq_comm w rq (cd_axis w hq))
  exact bmo_budget w hl lk sum (count_one w) hn hq hc kg (brv_unit w hk) gc am_one_left
    aq (within_trans w it tn) np cp gh qd cap am_one_left sq

#print axioms brv_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
