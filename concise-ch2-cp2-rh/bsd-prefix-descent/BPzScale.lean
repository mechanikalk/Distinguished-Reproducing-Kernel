import BSrReturn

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
variable {E₀ : X}

/-- Scale n c ≤ 2 g by 8 k and cancel n against the square bound.
    The tail length satisfies n ≤ 8 b, so cancelling eight gives k c ≤ l b. -/
theorem bpz_scale {K₀ : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (four : IntrinsicSum Q u u v)
    (eight : IntrinsicSum Q v v p) (sixteen : IntrinsicSum Q p p q)
    (hk : rc_count Q e o k) (scale : am_mul Q e o q k K₀)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hb : rc_count Q e o b) (pb : am_mul Q e o p b z) (nz : Within Q e o n z)
    (hc : rc_count Q e o c) (he : rc_count Q e o g)
    (nc : am_mul Q e o n c x) (gg : IntrinsicSum Q g g r) (ar : Within Q e o x r)
    (kg : am_mul Q e o K₀ g m) (ln : am_mul Q e o l n t)
    (tn : am_mul Q e o t n s) (ms : Within Q e o m s)
    (kc : am_mul Q e o k c i) (lb : am_mul Q e o l b h) : Within Q e o i h := by
  have hu := rc_succ (count_one w) two
  have hv := count_add w hu hu four
  have hp := count_add w hv hv eight
  have nu := ri_two_live w two
  have np := aq_live w ((ri_double w two).mpr eight) nu
    (aq_live w ((ri_double w two).mpr four) nu nu)
  have hi := count_mul w hk hc kc
  have hh := count_mul w hl hb lb
  obtain ⟨d,hd,pk⟩ := cd_mul w hp hk
  obtain ⟨a,_,dg⟩ := cd_mul w hd he
  have grp := an_group w
  have aa := ad_right w grp (ad_right w grp sixteen pk pk scale) dg dg kg
  have dr := packet_commute w ((ri_double w two).mpr gg) dg ((ri_double w two).mpr aa)
  obtain ⟨j,hj,pi'⟩ := cd_mul w hp hi
  obtain ⟨y,_,dx⟩ := cd_mul w hd (count_mul w hn hc nc)
  have nj := packet_commute w (am_compose w pk kc pi') nc dx
  have jt := be_order w hn nn hj (count_mul w hl hn ln) nj (aq_comm w tn (cd_axis w hn))
    (within_trans w (be_mono w hd ar dx dr) ms)
  obtain ⟨v₁,_,ph⟩ := cd_mul w hp hh
  exact be_order w hp np hi hh pi' ph
    (within_trans w jt (be_mono w hl nz ln (packet_commute w pb lb ph)))

#print axioms bpz_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
