import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c n z A B Z : X}

/-- A blank ordinate would give A³ + B³c = 0. The second term
    is a multiple of n, while the prime product test excludes
    such a multiple for the first term. -/
theorem br_live (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hc : Whole Q e o c)
    (pt : BJPoint Q e o c z Z) (Bz : am_mul Q e o B z A)
    (even : BPEven Q e o n B) (ha : Whole Q e o A)
    (odd : ¬ BPEven Q e o n A) : ¬ SameRow Q Z o := by
  intro Zo
  obtain ⟨_,_,x,y,zx,ZZ,xc⟩ := pt
  have xo := (ag_rows w am_refl am_refl ((am_zero w ZZ).mpr (.inl Zo))).mp xc
  have hB : Whole Q e o B := by
    obtain ⟨a,h,na⟩ := even
    exact whole_mul w (.inl prime.1) h na
  obtain ⟨k,cube,ak⟩ := denominator_cube w (ad_axis w Bz)
  obtain ⟨u,kx,_⟩ := am_total w ak x
  obtain ⟨v,kc,_⟩ := am_total w ak c
  have uv := ag_distrib w xo kx kc (am_zero_right w ak)
  obtain ⟨_,aa,au⟩ := hs_cube_product w cube zx Bz kx
  obtain ⟨_,bb,bk⟩ := cube
  have ek := bp_even_times w even (whole_mul w hB hB bb) bk
  have eu := bp_even_neg w (bp_even_times w ek hc kc) (an_swap w uv)
  have os := bp_odd_product w prime ha ha odd odd aa
  exact bp_odd_product w prime ha (whole_mul w ha ha aa) odd os au eu

#print axioms br_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
