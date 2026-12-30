import BHsCompare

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

variable {F₁ : X}

/-- One comparison suffices for every common clearing of these two sums. -/
theorem bhs_ratio (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (scale : BMagCover Q e o s (BSmSize Q e o G))
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (hk : rc_count Q e o k) (hF : rc_count Q e o F₁)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d p) (eight : am_mul Q e o d p q)
    (ss : IntrinsicSum Q s s t) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tt : am_mul Q e o t t d₁) (dd : IntrinsicSum Q d₁ d₁ a) (aa : IntrinsicSum Q a a b)
    (hb : rc_count Q e o b) (hg : rc_count Q e o g)
    (bg : am_mul Q e o b s g) (qg : am_mul Q e o q g c) (nc : ¬ SameRow Q c o)
    (ck : am_mul Q e o c k F₁)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x i) (ii : am_mul Q e o i i m)
    (mz : IntrinsicSum Q m m z) (zn : Within Q e o z n)
    (tx : am_mul Q e o t x j) (jj : am_mul Q e o j j u)
    (uN : IntrinsicSum Q u u N) (nN : Within Q e o n N)
    (avg : ∀ L H U V k, BIvHarmonic Q e o N L H →
      rpow_at Q e o L e U → rpow_at Q e o H e V → am_mul Q e o U F₁ k →
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
        BHsAverage Q e o G k V n)
    (hL : rc_count Q e o l) (nL : ¬ SameRow Q l o)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) n x₁)
    (size : BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) n A)
    (kz : am_mul Q e o k x₁ y) : Box Q e o y A := by
  have hj := count_mul w ht hx tx
  have hu := count_mul w hj hj jj
  obtain ⟨C,hC,nC,common⟩ := count_common_multiple w (count_add w hu hu uN)
  obtain ⟨L,hl,CL⟩ := cd_mul w hC hL
  obtain ⟨r,_,sl⟩ := cd_mul w hs hl
  obtain ⟨D₁,hD,sC⟩ := cd_mul w hs hC
  have DL := am_compose w sC CL sl
  have cover : BACovers Q e o N L :=
    fun _ hd nd dN => cd_trans w (common _ hd nd dN) ⟨l,hL,CL⟩
  obtain ⟨X₁,Dz,_⟩ := am_total w (cd_axis w hD) x₁
  obtain ⟨hz,large⟩ := bcn_enlarge w data hn hL hD DL mean Dz
  have h0 : rc_count Q e o o := rc_null am_refl
  have hA := (bhs_lower w data h0 ((rc_add_zero w am_refl).mpr am_refl)
    ⟨n,hn,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1⟩ hL
    (bo_start am_refl am_refl) h0 (bo_inside w) size (am_zero_right w (cd_axis w h0))).1
  obtain ⟨B,_,Da⟩ := cd_mul w hD hA
  have absMean := (bcn_enlarge w (bmag_size_data w data) hn hL hD DL size Da).2
  obtain ⟨Y,Dy,_⟩ := am_total w (cd_axis w hD) y
  have paid := bhs_compare w data scale hs ns hn nz hk hF two four eight ss ht nt
    tt dd aa hb hg bg qg nc ck hx nx sx ii mz zn tx jj uN nN avg hl
    (aq_live w CL nC nL) cover sl (whole_mul w (.inl hD) hz Dz) large absMean
    (packet_commute w Dz kz Dy)
  exact be_drop w hD (aq_live w sC ns nC) hA (whole_mul w (.inl hk) hz kz) Dy Da paid

#print axioms bhs_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
