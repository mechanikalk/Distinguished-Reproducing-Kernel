import BSSquares
import BSNecessary
import BSRecover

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


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- The two measured distances multiply to the very same prime trace.
    A single signed distance detects exactly the tangent residuals. -/
def BSPoint (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i p c a : X) : Prop :=
  ∀ x y, ZRational Q e o x → ZRational Q e o y → FibrePoint Q e o c x y →
    (∃ r, BSFactor Q e a x r) ∧ ∀ r, BSFactor Q e a x r →
      BSRow Q e o a r ∧ ¬ SameRow Q r o ∧
      (BPFromContact Q e o c x ↔ BSSquare Q e o a r) ∧
      ∀ b v t, IntrinsicSum Q a b o → BSFactor Q e b x v →
        BPTrace Q e o K L i p x t → am_mul Q e o r v t

theorem bs_norm (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o)
    (bb : am_mul Q e o b b d) (qd : IntrinsicSum Q q d T)
    (eb : IntrinsicSum Q e b x) (ba : IntrinsicSum Q b a r)
    (ag : IntrinsicSum Q a g o) (xv : BSFactor Q e g x v) : am_mul Q e o r v T := by
  have grp := an_group w
  obtain ⟨_,eb',bg⟩ := xv
  have bv := (ag_rows w (grp.cancel eb' eb am_refl) am_refl am_refl).mp bg
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have av := az_rotate w ag (an_swap w bv) (zero b).1
  have st := az_rotate w (an_swap w qs) qd (zero d).1
  have rr := an_sum_axis w (ad_axis w bb) (ad_axis w aa) ba
  obtain ⟨_,vr,_⟩ := am_total w (az_diff_axis w (ad_axis w aa) (ad_axis w bb) av) r
  have gap := bp_square_gap w aa bb (an_swap w ba) av vr
  exact am_move w (aq_comm w vr rr) am_refl am_refl (grp.cancel gap st am_refl)

theorem bs_point (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (aa : am_mul Q e o a a s) (qs : IntrinsicSum Q q s o) (na : ¬ ZRational Q e o a) :
    BSPoint Q e o K L i p c a := by
  intro x y rx ry pt
  obtain ⟨all,read⟩ := bs_factors w (ad_axis w aa) na rx
  refine ⟨all,?_⟩
  intro r xr
  obtain ⟨hr,nr,_⟩ := read r xr
  obtain ⟨b,eb,ba⟩ := xr
  have one := zr_whole w (.inl (count_one w))
  have rb := zr_sub w rx one eb
  have rq := zr_add w one (zr_add w one one two) en
  have nq := (ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) (an_swap w en)).2
  obtain ⟨d,bb,_⟩ := am_total w (zr_axis w rb) b
  obtain ⟨T,qd⟩ := (an_group w).reversible.toProbeSum.total q d
  have trace : BPTrace Q e o K L i p x T :=
    ⟨b,eb,(hj_trace w kc lc hi hp pn bb en).mpr qd⟩
  have test := bc_iff w kc lc hi hp pn two en curve nn qj rx ry pt eb trace
  refine ⟨hr,nr,test.trans ⟨bs_recover w aa nq qs rb bb qd ba,?_⟩,?_⟩
  · rintro ⟨u,hu,uu⟩
    exact bs_necessary w aa na rq qs rb bb qd ba hu uu
  rintro g v t ag xv ⟨_,eb',tr⟩
  have eq := (an_group w).cancel eb eb' am_refl
  have val := (hj_trace w kc lc hi hp pn (am_move w bb eq eq am_refl) en).mp tr
  exact bs_norm w aa qs bb val eb ba ag xv

#print axioms BSPoint
#print axioms bs_norm
#print axioms bs_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
