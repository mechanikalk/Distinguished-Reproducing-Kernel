import RHWindowStrict

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- A diagnostic for any proposed identification. At 2s−1=i,
    the roots 1+i and its adjoint have opposite squares. A two-step
    trace therefore vanishes at this very parameter. -/
theorem window_sample (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ s a c z p n q, IntrinsicSum Q s a e ∧ IntrinsicSum Q a i s ∧
      Critical Q e o s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧ IntrinsicSum Q e z o ∧
      IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧ IntrinsicSum Q e e n ∧ NormAt Q e o p n ∧
      am_mul Q e o p p q ∧ PrimeBand Q e o n s ∧ PathTrace Q e o S K L z q o ∧
      TraceApproach Q e o S K L s ∧ TraceDecay Q e o S K L s := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨s,a,d,c,z,rs,id',sa,ad,cs,shift,ez,line⟩ :=
    powers_point w hi (ro_unit w) (show am_mul Q e o e e e from am_one_left)
  have di := am_congr w id' (am_one_right w (turn_axis w hi)) am_refl am_refl
  have ai := (ag_rows w am_refl di am_refl).mp ad
  obtain ⟨p,n,ei,two,pn,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨b,pb,prod⟩ := id pn
  obtain ⟨_,sum⟩ := total p b
  have unit : Whole Q e o e := .inl (count_one w)
  have ss := gaussian_trace w hi unit unit (am_one_right w (turn_axis w hi)) ei pb sum
  have split := (ag_rows w am_refl am_refl (group.single ss two)).mp sum
  obtain ⟨q,pp,_⟩ := am_total w (ad_axis w prod) p
  obtain ⟨B,bb,_⟩ := am_total w (am_star_axis w (am_star_rev w pb)) b
  obtain ⟨_,qs⟩ := total q B
  obtain ⟨_,nn⟩ := total n n
  have cancel := residual_square w pb prod pp bb split ((ri_double w two).mpr nn) qs nn
  have zero := group.cancel (an_swap w cancel)
    (group.reversible.toProbeSum.zero (ra_origin w) _).2 am_refl
  have nz := ro_back w two ez
  have band : PrimeBand Q e o n s := ⟨c,z,e,n,p,b,cs,shift,nz,two,pb,prod,split⟩
  have ak := rpow_succ (rpow_one w (ad_axis w pp)) two pp
  have bk := rpow_succ (rpow_one w (ad_axis w bb)) two bb
  obtain ⟨r,pr,path⟩ := powers_trace w hi eq k' l' hp pn (az_diff_axis w am_unit (am_null w) ez)
    nz two split prod ak bk ((ag_rows w am_refl am_refl zero).mp qs)
  have square := am_move w pp am_refl am_refl (rpow_unique w ak pr)
  have near := residual_approach w cs shift path
  exact ⟨s,a,c,z,p,n,r,sa,ai,line,cs,shift,ez,ei,hp,two,pn,square,band,path,near,
    gap_approach w hi eq k' l' rs near⟩

#print axioms window_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
