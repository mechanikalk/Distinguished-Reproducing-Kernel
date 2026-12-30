import BKInterpolate
import BEOrder
import BDsHarmonic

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The sign of the scaled first scan selects a larger scaled total
    at one of the two interpolation endpoints. Its value times the
    spacing bounds the entire positive contribution from above. -/
theorem byi_peak (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hn : rc_count Q e o n)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (read : BKAt Q e o F n s v) (kv : am_mul Q e o k v x)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    ∃ i a u y b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
      am_mul Q e o s i a ∧ Within Q e o a n ∧ BOTotal Q e o F i u ∧
      am_mul Q e o k u y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o ∧
      am_mul Q e o s y b ∧ Within Q e o x b ∧
      (∃ q r, CountDivision Q e o s n q r ∧ (SameRow Q i q ∨ IntrinsicSum Q i e q)) := by
  obtain ⟨i,q,r,l,t,A,B,a,b,u,hi,iq,div,re,hl,lt,old,cur,first,_,Au,la,tb,ab⟩ :=
    bk_interpolate w data hs ns hn read
  have grp := an_group w
  have ht := rc_succ div.2.1 re
  have axis := ad_axis w kv
  obtain ⟨g,kA,_⟩ := am_total w axis A
  obtain ⟨h,kB,_⟩ := am_total w axis B
  obtain ⟨j,ku,_⟩ := am_total w axis u
  have gj := ag_distrib w Au kA ku kB
  have pick : ∃ d z y, rc_count Q e o d ∧ (SameRow Q d q ∨ IntrinsicSum Q d e q) ∧
      BOTotal Q e o F d z ∧ am_mul Q e o k z y ∧ Within Q e o g y ∧ Within Q e o h y := by
    rcases whole_mul w hk (bo_signed w data first) ku with hj|⟨c,hc,cj⟩
    · exact ⟨q,B,h,div.1,.inl am_refl,cur,kB,⟨j,hj,gj⟩,bo_inside w⟩
    refine ⟨i,A,g,hi,?_,old,kA,bo_inside w,⟨c,hc,?_⟩⟩
    · rcases iq with ⟨io,qo⟩|ie
      · exact .inl (am_trans io (am_rev qo))
      exact .inr ie
    exact defect_assoc w gj (an_swap w cj) (grp.reversible.toProbeSum.zero (ra_origin w) g).2
  obtain ⟨d,z,y,hd,dq,total,kz,gy,hy⟩ := pick
  obtain ⟨p,ka,_⟩ := am_total w axis a
  obtain ⟨m,kb,_⟩ := am_total w axis b
  obtain ⟨L,ly,_⟩ := am_total w (cd_axis w hl) y
  obtain ⟨T,ty,_⟩ := am_total w (cd_axis w ht) y
  obtain ⟨v',sy,_⟩ := am_total w (cd_axis w hs) y
  have xv := bds_harmonic_add w (be_mono w hl gy (packet_commute w kA la ka) ly)
    (be_mono w ht hy (packet_commute w kB tb kb) ty)
    (ag_distrib w ab ka kb kv) (ad_right w grp lt ly ty sy)
  have positive : ¬ Within Q e o y o := by
    intro yo
    exact nx (count_bound_antisymm w
      (within_trans w xv (be_mono w hs yo sy (am_zero_right w (cd_axis w hs))))
      ⟨x,hx,(grp.reversible.toProbeSum.zero (ra_origin w) x).1⟩)
  have live : ¬ SameRow Q y o := fun yo =>
    positive ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yo⟩
  have cy : rc_count Q e o y := by
    rcases whole_mul w hk (bo_signed w (bo_sum_data w data) total) kz with cy|⟨c,hc,cy⟩
    · exact cy
    exact (positive ⟨c,hc,an_swap w cy⟩).elim
  obtain ⟨a',_,sd⟩ := cd_mul w hs hd
  refine ⟨d,a',z,y,v',hd,fun do' => live ((am_zero w kz).mpr (.inr (bk_empty w do' total))),
    sd,?_,total,kz,cy,live,sy,xv,⟨q,r,div,dq⟩⟩
  have le : Within Q e o d q := by
    rcases dq with eq|de
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
    exact ⟨e,count_one w,de⟩
  obtain ⟨b',sq,br⟩ := div.2.2.2
  exact within_trans w (be_mono w hs le sd sq) ⟨r,div.2.1,br⟩

#print axioms byi_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
