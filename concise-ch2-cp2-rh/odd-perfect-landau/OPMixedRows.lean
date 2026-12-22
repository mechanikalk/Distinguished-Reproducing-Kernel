import OPMixedPower


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Extract the full power at any prime of the residual factor.
    Both the multiplicity bound and the bound on the entire sum
    hold there. The latter passes down to every smaller power. -/
theorem op_mixed_rows {A P' G Z U V D' I E J T F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (hG : rc_count Q e o G)
    (eg : Smaller Q e o e G) (dg : IntrinsicSum Q d G r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hz : rc_count Q e o z)
    (uz : am_mul Q e o u z Z) (uu : IntrinsicSum Q u u U)
    (ll : IntrinsicSum Q U U V) (vr : Within Q e o V r)
    (base : DivisorRead Q e o Z c s) (au : am_mul Q e o A u s)
    (hh : rc_count Q e o h) (dh : IntrinsicSum Q h h m) (mk : Smaller Q e o m k)
    (hm : rc_count Q e o m) (me : IntrinsicSum Q m e D')
    (de : IntrinsicSum Q D' e I) (ie : IntrinsicSum Q I e E)
    (em : am_mul Q e o E m J) (tj' : IntrinsicSum Q t J T)
    (mt : am_mul Q e o m T F) (fk : Within Q e o F k)
    (hq : CountPrime Q e o q) (qz : CountDvd Q e o q Z) :
    ∃ j Y l b x B g y W, CountMultiplicity Q e o q Z j ∧ rpow_at Q e o q j Y ∧
      DivisorRead Q e o Y l b ∧ CountMultiplicity Q e o r b x ∧
      rpow_at Q e o r x B ∧ rc_count Q e o g ∧ (¬ CountDvd Q e o r g) ∧
      am_mul Q e o g B b ∧ CountDvd Q e o g u ∧ am_mul Q e o m x y ∧
      Within Q e o y k ∧ rpow_at Q e o b h W ∧ Smaller Q e o W A ∧
      ∀ j' Y' l' b' W', rpow_at Q e o q j' Y' → CountDvd Q e o Y' Z →
        DivisorRead Q e o Y' l' b' → rpow_at Q e o b' h W' → Smaller Q e o W' A := by
  obtain ⟨j,Y,f',l,b,t',a,tj,full,ym,_,scan,other,_,ba⟩ := op_split_read w hq base
  obtain ⟨hY,_,hb⟩ := count_read_counts w scan.2
  obtain ⟨hm',_,ha⟩ := count_read_counts w other.2
  have hit : CountDvd Q e o Y Z := ⟨f',hm',ym⟩
  have nb := (divisor_prefix_live w hY scan.2 scan.1).2
  obtain ⟨x,B,g,tx,rx,hg,ng,rg,gb,div⟩ := op_mixed_factor w hr pow hu au hb nb ⟨a,ha,ba⟩
  have gu := divisor_within w hg nu div
  obtain ⟨y,_,mx⟩ := cd_mul w hm (rpow_count rx)
  have nj := (multiplicity_support w hq tj).mp qz
  have yk := op_mixed_weight w two three hr hG eg dg pow first pe zz hu nu hz uz uu ll vr
    hq full nj hit scan rx hg ng gu gb hm me de ie em tj' mt fk mx
  have gr := within_trans w gu (within_trans w ⟨u,hu,uu⟩
    (within_trans w ⟨U,count_add w hu hu uu,ll⟩ vr))
  obtain ⟨W,_,bw,_⟩ := rpow_total w (cd_axis w hb) hh
  have wa := op_mixed_power w hr pow rx hg gr gb hh dh mk mx yk bw
  refine ⟨j,Y,l,b,x,B,g,y,W,tj,full,scan,tx,rx,hg,rg,gb,div,mx,yk,bw,wa,?_⟩
  intro j' Y' l' b' W' small yz read bw'
  have ij := (multiplicity_greatest w hq tj).2 j' Y' small yz
  have bb := op_scan_longer w hq small full read scan ij
  have hb' := (count_read_counts w read.2).2.2
  exact op_limit_strict w (op_period_power_count w hb' bw') (op_period_power_count w hr.1 pow)
    (op_pow_base w hb' bw' bw bb) wa

#print axioms op_mixed_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
