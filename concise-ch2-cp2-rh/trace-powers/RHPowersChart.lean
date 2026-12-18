import RHPowersLength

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

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- At this shift the two local roots are adjoints. This defines a
    set of test parameters, with no reference to limits or zero sets. -/
def PrimeBand (Q : X → X → Prop) (e o n s : X) : Prop :=
  ∃ c z j t α β, Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
    IntrinsicSum Q n z j ∧ IntrinsicSum Q j e t ∧
    am_star Q e o α β ∧ am_mul Q e o α β n ∧ IntrinsicSum Q α β t

/-- Divide a root by the positive square root of its norm. -/
theorem powers_normalize (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (ab : am_star Q e o α β) (prod : am_mul Q e o α β n) :
    ∃ u v, am_star Q e o u v ∧ am_mul Q e o u v e ∧ am_mul Q e o b u α ∧ am_mul Q e o b v β := by
  have rb := ad_axis w bb
  obtain ⟨u,ub⟩ := ap_divide w rb (ad_axis w prod) pb.2
  have bu := aq_comm w ub rb
  obtain ⟨v,_,uv,_⟩ := am_star_total w (ad_axis w ub)
  obtain ⟨_,bv,_⟩ := am_total w rb v
  have bv' := am_move w bv am_refl am_refl
    (am_star_congr w (ac_star_product w (ro_self w pb.1) uv bu bv) ab am_refl)
  obtain ⟨m,um,_⟩ := am_total w (ad_axis w ub) v
  have nm := aq_quad w bu bv' bb um prod
  have me := (am_cancel w (aq_live w bb pb.2 pb.2) nm
    (am_one_right w (am_closed w bb rb))).mpr am_refl
  exact ⟨u,v,uv,am_move w um am_refl am_refl me,bu,bv'⟩

/-- If d²=−A² and A is positive, d/A is itself a quarter turn.
    The target parameter supplies the orientation. -/
theorem powers_turn (w : rw_marked Q e o f M D P) (pa : ro_positive Q e o A)
    (aa : am_mul Q e o A A m) (dd : am_mul Q e o d d z) (mz : IntrinsicSum Q m z o) :
    ∃ ι, Turn Q e o ι ∧ am_mul Q e o ι A d := by
  obtain ⟨ι,ia⟩ := ap_divide w (ad_axis w aa) (ad_axis w dd) pa.2
  obtain ⟨l,ii,_⟩ := am_total w (ad_axis w ia) ι
  have lm := aq_quad w ia ia ii aa dd
  obtain ⟨h,eh,_⟩ := (an_group w).inverse e
  have hm := (an_left w eh).mpr mz
  have rm := am_closed w aa (ad_axis w aa)
  have lh := (am_cancel w (aq_live w aa pa.2 pa.2) (aq_comm w lm rm) (aq_comm w hm rm)).mpr am_refl
  exact ⟨ι,⟨h,eh,am_move w ii am_refl am_refl lh⟩,ia⟩

/-- Write a target in the band as 2s−1=ι A, where A is the
    positive length of b−u and u is a unit phase. -/
theorem powers_chart (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q n e) (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (band : PrimeBand Q e o n s) :
    ∃ u x m A ι d a, NormAt Q e o u e ∧ IntrinsicSum Q u x b ∧ NormAt Q e o x m ∧
      ro_positive Q e o A ∧ am_mul Q e o A A m ∧ Turn Q e o ι ∧ am_mul Q e o ι A d ∧
      IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s := by
  obtain ⟨c,z,j,t,α,β,⟨a,_,_,_,sa,pr,neg,twice,four⟩,shift,nz,je,ab,prod,sum⟩ := band
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨u,v,uv,unit,bu,bv⟩ := powers_normalize w pb bb ab prod
  have nu : NormAt Q e o u e := ⟨v,uv,unit⟩
  obtain ⟨x,m,A,ux,xm,pa,aa⟩ := powers_length w ne pb bb nu
  obtain ⟨k,nk⟩ := total n e
  have tm := powers_center w pb bb uv unit ux xm bu bv sum nk
  have kz := an_swap w (az_rotate w (an_swap w nz) nk je)
  obtain ⟨_,mz'⟩ := total m z
  have zo := group.cancel (az_rotate w tm mz' kz) (group.reversible.toProbeSum.zero (ra_origin w) t).2 am_refl
  obtain ⟨d,ad⟩ := group.reversible.onto a s
  have dd := shift_square w sa pr neg twice four shift ad
  obtain ⟨ι,hi,id'⟩ := powers_turn w pa aa dd ((ag_rows w am_refl am_refl zo).mp mz')
  exact ⟨u,x,m,A,ι,d,a,nu,ux,xm,pa,aa,hi,id',sa,ad⟩

#print axioms PrimeBand
#print axioms powers_normalize
#print axioms powers_turn
#print axioms powers_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
