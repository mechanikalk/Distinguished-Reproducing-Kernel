import BMdReturn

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

/-- Two steps at the same multiplier b give a comparison across
    both steps. The excess of h·j over b·d is exactly i. -/
theorem bws_iterate (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (hd : rc_count Q e o d)
    (di : IntrinsicSum Q d i j) (je : IntrinsicSum Q j e b)
    (he' : IntrinsicSum Q d e h) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (bx : am_mul Q e o b x u) (hy' : am_mul Q e o h y v)
    (by' : am_mul Q e o b y r) (jz : am_mul Q e o j z s)
    (dz : am_mul Q e o d z t) (vu : Within Q e o v u) (sr : Within Q e o s r) :
    Within Q e o t u := by
  have hj := count_add w hd hi di
  have hh := rc_succ hd he'
  have hu := count_mul w hb hx bx
  have ht := count_mul w hd hz dz
  obtain ⟨k,_,dj⟩ := cd_mul w hd hj
  obtain ⟨l,hl,bd⟩ := cd_mul w hb hd
  obtain ⟨m,hm,prod⟩ := cd_mul w hh hj
  have kd := ad_right w (an_group w) je (aq_comm w dj (cd_axis w hj)) am_one_left bd
  have kj := ad_right w (an_group w) he' dj am_one_left prod
  have lm : Within Q e o l m :=
    ⟨i,hi,an_swap w (az_rotate w (an_swap w di) (an_swap w kd) (an_swap w kj))⟩
  obtain ⟨a,_,lz⟩ := cd_mul w hl hz
  obtain ⟨c,_,mz⟩ := cd_mul w hm hz
  obtain ⟨g,_,bv⟩ := cd_mul w hb (count_mul w hh hy hy')
  obtain ⟨q,_,bu⟩ := cd_mul w hb hu
  have ac := be_mono w hz lm (aq_comm w lz (cd_axis w hz)) (aq_comm w mz (cd_axis w hz))
  have cg := be_mono w hh sr (bhc_assoc w prod jz mz) (packet_commute w by' hy' bv)
  exact be_order w hb nb ht hu (bhc_assoc w bd dz lz) bu
    (within_trans w ac (within_trans w cg (be_mono w hb vu bv bu)))

#print axioms bws_iterate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
