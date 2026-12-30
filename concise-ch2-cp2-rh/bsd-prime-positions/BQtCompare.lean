import BQtError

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

/-- When z = k*x + h, a small h gives both growth comparisons.
    The second implication cancels the full positive multiplier k. -/
theorem bqt_compare (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : IntrinsicSum Q m m i)
    (hc : rc_count Q e o c) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hx : Whole Q e o x) (hh : Whole Q e o h)
    (kx : am_mul Q e o k x y) (yh : IntrinsicSum Q y h z)
    (err : BEBox Q e o i k c h) :
    (BEBox Q e o i e c x → BEBox Q e o m k c z) ∧
    (BEBox Q e o i k c z → BEBox Q e o m e c x) := by
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hq := rc_succ (count_one w) two
  have hi := count_add w hm hm mm
  have hy := whole_mul w (.inl hk) hx kx
  obtain ⟨s,kk⟩ := (an_group w).reversible.toProbeSum.total k k
  have qm := (ri_double w two).mpr mm
  have qk := (ri_double w two).mpr kk
  constructor
  · intro small
    have scaled := be_times w (be_self w hk) kx (am_one_right w (cd_axis w hk)) small
    exact be_reduce w hq (ri_two_live w two) hm hk hc (whole_add w hy hh yh) qm qk
      (be_add w hi hk hk scaled err yh kk)
  intro small
  have scaled := be_reduce w hq (ri_two_live w two) hm hk hc hy qm qk
    (be_diff w hi hk hk small err yh kk)
  obtain ⟨u,mx,_⟩ := am_total w (cd_axis w hm) x
  obtain ⟨v,my,_⟩ := am_total w (cd_axis w hm) y
  obtain ⟨d,hd,cc⟩ := cd_mul w hc hc
  obtain ⟨l,_,kd⟩ := cd_mul w hk hd
  exact ⟨u,d,d,mx,cc,am_one_left,be_drop w hk nk hd (whole_mul w (.inl hm) hx mx)
    (packet_commute w mx kx my) kd (be_read w scaled my cc kd)⟩

#print axioms bqt_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
