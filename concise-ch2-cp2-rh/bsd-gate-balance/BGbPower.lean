import BGeReturn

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

/-- N ≤ x p and d ≤ p give N d^i ≤ x p^(i+1). -/
theorem bgb_power (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ij : IntrinsicSum Q i e j) (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (Ny : am_mul Q e o N y u)
    (hx : rc_count Q e o x) (px : am_mul Q e o x v z)
    (xp : am_mul Q e o x p t) (Nt : Within Q e o N t) :
    Within Q e o u z := by
  obtain ⟨r,pr,hr⟩ := bmo_pow w hp.1 (rpow_count dy)
  have yr := bmo_mono w hd hp.1 ⟨e,count_one w,de⟩ dy pr
  have tr := am_compose w xp ((rpow_step w pr ij).mp pv) px
  have hy := bmo_count w hd dy
  have ht := count_mul w hx hp.1 xp
  exact bmo_mul w hy ht yr Nt (aq_comm w Ny (cd_axis w hy)) (aq_comm w tr (cd_axis w hr))

/-- For a prime p = d+1, we have p ≤ 2d. Thus p ≤ s N
    gives p^(i+1) ≤ s 2^i N d^i at every depth. -/
theorem bgb_upper (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ij : IntrinsicSum Q i e j) (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (hN : rc_count Q e o N) (Ny : am_mul Q e o N y u)
    (hs : rc_count Q e o s) (sN : am_mul Q e o s N t) (low : Within Q e o p t)
    (two : IntrinsicSum Q e e a) (pow : rpow_at Q e o a i b)
    (st : am_mul Q e o s b k) (ku : am_mul Q e o k u z) :
    Within Q e o v z := by
  have nd := fun eq => hp.2.2.1 (am_rev ((rc_add_zero w eq).mp (an_swap w de)))
  have ha := rc_succ (count_one w) two
  obtain ⟨l,hl,ad⟩ := cd_mul w ha hd
  have pl := bds_harmonic_add w (bo_inside w) (be_pos w hd nd) de ((ri_double w two).mp ad)
  obtain ⟨r,pr,hr⟩ := bmo_pow w hp.1 (rpow_count dy)
  obtain ⟨c,hc,by'⟩ := cd_mul w (bmo_count w ha pow) (bmo_count w hd dy)
  have rc := bmo_mono w hp.1 hl pl pr ((rpow_product w ad pow dy).mpr by')
  have tc := aq_quad w st Ny sN by' ku
  exact bmo_mul w hr (count_mul w hs hN sN) rc low
    (aq_comm w ((rpow_step w pr ij).mp pv) (cd_axis w hr)) (aq_comm w tc (cd_axis w hc))

#print axioms bgb_power
#print axioms bgb_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
