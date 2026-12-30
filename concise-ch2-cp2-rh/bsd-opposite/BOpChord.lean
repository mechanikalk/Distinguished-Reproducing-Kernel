import BOpLine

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

/-- Through the common endpoint i the entries cost at most k i.
    The same error bound k i u² applies at every offset through u. -/
theorem bop_chord (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (hu : rc_count Q e o u) (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o)
    (zu : IntrinsicSum Q z u i) (ki : am_mul Q e o k i b)
    (bu : am_mul Q e o b u d) (du : am_mul Q e o d u h)
    (hj : rc_count Q e o j) (ju : Within Q e o j u) (zj : IntrinsicSum Q z j n)
    (slope : BOScan Q e o G o z a) (left : BOTotal Q e o G z c)
    (right : BOTotal Q e o G n x) (ja : am_mul Q e o j a y) (cy : IntrinsicSum Q c y t)
    (err : IntrinsicSum Q t v x) : Box Q e o v h := by
  have hb := count_mul w hk (count_add w hz hu zu) ki
  have hd := count_mul w hb hu bu
  obtain ⟨q,_,dj⟩ := cd_mul w hd hj
  refine be_extent w (be_mono w hd ju dj du) ?_
  refine bop_window (n:=u) w (bo_sum_data w data) hz hd am_unit ?_ hj ju zj left right
    ja cy err am_one_left dj
  intro l r s g p hl lu zl read ag gp
  obtain ⟨q,_,bl⟩ := cd_mul w hb hl
  refine be_extent w (be_mono w hb lu bl bu) ?_
  refine bop_window (n:=u) w data hz hb am_unit ?_ hl lu zl slope read
    (am_zero_right w (cd_axis w hl)) ((rc_add_zero w am_refl).mpr am_refl) ag gp bl
  intro l r s g p hl lu zl hit og gp
  have hr := count_add w hz hl zl
  have nr := fun ro => nz (ro_proper w (roc_nonnegative w hz) (roc_nonnegative w hl)
    ((ag_rows w am_refl am_refl ro).mp zl)).1
  obtain ⟨q,_,kr⟩ := cd_mul w hk hr
  have ri := bds_harmonic_add w (bo_inside w) lu zl zu
  have gs := (rc_add_zero w am_refl).mp (an_swap w og)
  exact be_extent w (be_mono w hk ri kr ki)
    (bo_box w (am_congr w am_one_left gp am_refl (am_rev gs)) (linear r s q hr nr hit kr))

#print axioms bop_chord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
