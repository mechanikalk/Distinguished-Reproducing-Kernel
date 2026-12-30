import BCNecessary
import BCBack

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


variable {g h A B C G H R S T U V W Y Z : X}

/-- Recover the rate m from the two square readings. The source is
    then fixed by the residual sum and tested against both columns. -/
theorem bc_recover (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rz : ZRational Q e o z) (eb : IntrinsicSum Q e b z)
    (read : BPTrace Q e o K L i p z T)
    (zt : IntrinsicSum Q z n t) (nt : ¬ SameRow Q t o)
    (dist : BPSquare Q e o t) (second : BCSecond Q e o b T) :
    BPFromContact Q e o c z := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  obtain ⟨u,ru,uu⟩ := dist
  obtain ⟨B,s,S,_,BB,bB,ss,l,rl,ll⟩ := second
  obtain ⟨m,um⟩ := grp.reversible.onto u l
  have rm := zr_sub w rl ru um
  obtain ⟨U,mm,_⟩ := am_total w (zr_axis w rm) m
  obtain ⟨h,zh⟩ := grp.reversible.onto z U
  have rh := zr_sub w (zr_mul w rm rm mm) rz zh
  obtain ⟨x,xn⟩ := ap_divide w (zr_axis w rn) (zr_axis w rh) (ri_two_live w two)
  have nx := aq_comm w xn (zr_axis w rn)
  have rx := bp_div w rn rh (ri_two_live w two) nx
  have xx := (ri_double w two).mp nx
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  obtain ⟨v,mu,_⟩ := am_total w (zr_axis w rm) u
  obtain ⟨R,rv⟩ := grp.reversible.toProbeSum.total r v
  obtain ⟨A,bR⟩ := grp.reversible.toProbeSum.total b R
  have sum := bc_step w two eb xr zt xx (an_swap w zh) mm uu mu (an_swap w um) ll rv bR
  have RB := grp.cancel bR bB (ri_half_unique w sum ss am_refl)
  obtain ⟨d,prod,_⟩ := am_total w (zr_axis w (zr_add w rx rn xr)) u
  have cut := (bc_factor w kc lc hi hp pn en curve rz read zt nt uu prod mu rv).mpr
    (am_move w BB (am_rev RB) (am_rev RB) am_refl)
  exact bc_back w kc lc hi hp pn two en curve rx rz rm ru xr zt nt xx (an_swap w zh) mm uu prod cut

/-- With just an abscissa the two tests must be imposed together.
    They force a rational source and hence the missing target point. -/
theorem bc_raw (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rz : ZRational Q e o z) (eb : IntrinsicSum Q e b z)
    (zt : IntrinsicSum Q z n t) (read : BPTrace Q e o K L i p z T) :
    BPFromContact Q e o c z ↔
      (¬ SameRow Q t o ∧ BPSquare Q e o t) ∧ BCSecond Q e o b T := by
  constructor
  · intro from'
    obtain ⟨_,⟨y,ry,pt⟩,sq⟩ := bp_obstruction w kc lc hi hp pn two en curve nn qj from'
    have dist := (bp_filter w kc lc hi hp pn two en curve nn qj rz ry pt zt read).mp (sq T read)
    exact ⟨dist,bc_necessary w kc lc hi hp pn two en curve eb read zt dist.1 from'⟩
  rintro ⟨⟨nt,dist⟩,second⟩
  exact bc_recover w kc lc hi hp pn two en curve rz eb read zt nt dist second

/-- On any rational point, a square trace recovers the first square
    (the distance), even though it need not recover a contact. -/
theorem bc_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rz : ZRational Q e o z) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c z y)
    (eb : IntrinsicSum Q e b z) (read : BPTrace Q e o K L i p z T) :
    BPFromContact Q e o c z ↔ BCSecond Q e o b T := by
  obtain ⟨t,zt⟩ := (an_group w).reversible.toProbeSum.total z n
  have raw := bc_raw w kc lc hi hp pn two en curve nn qj rz eb zt read
  refine ⟨fun hit => (raw.mp hit).2,?_⟩
  intro second
  obtain ⟨B,_,_,rb,BB,_⟩ := id second
  exact raw.mpr ⟨(bp_filter w kc lc hi hp pn two en curve nn qj rz ry pt zt read).mp
    ⟨B,rb,BB⟩,second⟩

#print axioms bc_recover
#print axioms bc_raw
#print axioms bc_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
