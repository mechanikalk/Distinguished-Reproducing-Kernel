import BDTrace
import BDFactor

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Ask which linear and quadratic coefficients reproduce the
    observed trace after every change of the first parameter.
    The other parameter is still determined by the unit sum. -/
def BDExpansion (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (x m j : X) : Prop :=
  ∀ s t u z d, BDRead Q e o s t u z → IntrinsicSum Q x d s →
    ∀ T, HVAt Q C z z T e ↔
      ∃ a b, am_mul Q e o j d a ∧ IntrinsicSum Q m a b ∧ am_mul Q e o d b T

/-- The coefficient m is four times the difference x−y.
    Its sign is fixed by which parameter is varied. -/
theorem bd_expand (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (pair : SixthPair Q e o x y)
    (yh : IntrinsicSum Q y h x) (jh : am_mul Q e o j h m) :
    BDExpansion Q e o C x m j := by
  have grp := an_group w
  intro s t u z d read xd T
  obtain ⟨g,hg⟩ := grp.reversible.toProbeSum.total h d
  have yg := az_rotate w yh hg xd
  have rd := az_diff_axis w (ad_axis w pair.2.2) (ad_axis w read.2.1) xd
  have rg := az_diff_axis w pair.1 (ad_axis w read.2.1) yg
  obtain ⟨r,dg,_⟩ := am_total w rd g
  have ur := (bd_factor w pair read.1 read.2.1 xd yg).mp dg
  have rj := ad_axis w jh
  obtain ⟨A,jd,_⟩ := am_total w rj d
  obtain ⟨B,jg,_⟩ := am_total w rj g
  have mb := ag_distrib w hg jh jd jg
  obtain ⟨U,db,_⟩ := am_total w rd B
  have jr := aq_comm w (am_compose w dg (aq_comm w jg rg) db) rj
  have eq := bd_trace (t:=T) (a:=e) w hi hp pn seq two en nn read ur
  constructor
  · intro val
    exact ⟨A,B,jd,mb,am_move w db am_refl am_refl (am_congr w jr (eq.mp val).1 am_refl am_refl)⟩
  rintro ⟨a,b,ja,ma,dt⟩
  have same := grp.single ((ag_rows w am_refl (am_congr w jd ja am_refl am_refl) am_refl).mp mb) ma
  exact eq.mpr ⟨am_move w jr am_refl am_refl (am_congr w db dt am_refl same),am_refl⟩

#print axioms BDExpansion
#print axioms bd_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
