import SignedTraceNorm
import SignedAntilinear
import SignedDomains

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Polarization with three diagonal evaluations. The two input
    vectors are (a,x) and (b,y). Their sum is (c,z). -/
def hs_contrast (Q : X → X → Prop) (e o a x b y t : X) :=
  ∃ c z i j k d, IntrinsicSum Q a b c ∧ IntrinsicSum Q x y z ∧
    hs_pair Q e o true a x a x i ∧ hs_pair Q e o true b y b y j ∧
    hs_pair Q e o true c z c z k ∧ IntrinsicSum Q i j d ∧ IntrinsicSum Q d t k

theorem hs_diagonal_sum (w : rw_marked Q e o f M D P)
    (aa : hs_pair Q e o true a x a x i) (bb : hs_pair Q e o true b y b y j)
    (h : hs_pair Q e o true a x b y q) (g : hs_pair Q e o true b y a x p)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z)
    (ij : IntrinsicSum Q i j d) (qp : IntrinsicSum Q q p t) (dt : IntrinsicSum Q d t k) :
    hs_pair Q e o true c z c z k := by
  obtain ⟨u,ip⟩ := (an_group w).reversible.toProbeSum.total i p
  obtain ⟨v,jq⟩ := (an_group w).reversible.toProbeSum.total j q
  have ca := hs_add w aa g ab xy ip
  have cb := hs_add w h bb ab xy (an_swap w jq)
  have uv := raq_medial w ij (an_swap w qp) ip jq dt
  exact hs_add_right w (sign := true) (T := (c,z)) (U := (a,x)) (V := (b,y))
    (W := (c,z)) ca cb ab xy uv

theorem hs_contrast_iff (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o true a x b y q) :
    hs_contrast Q e o a x b y t ↔ hs_trace Q e o q t := by
  obtain ⟨ra,rb⟩ := hs_args w h
  constructor
  · rintro ⟨c,z,i,j,k,d,ab,xy,aa,bb,cc,ij,dt⟩
    obtain ⟨p,g⟩ := hs_total w true rb ra y x
    obtain ⟨s,qp⟩ := (an_group w).reversible.toProbeSum.total q p
    obtain ⟨l,ds⟩ := (an_group w).reversible.toProbeSum.total d s
    have gg := hs_diagonal_sum w aa bb h g ab xy ij qp ds
    have st := (an_group w).cancel ds dt (hs_unique w gg cc)
    exact ⟨p,hs_adjoint w h g,(ag_rows w am_refl am_refl st).mp qp⟩
  rintro ⟨p,star,qp⟩
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨i,aa⟩ := hs_total w true ra ra x x
  obtain ⟨j,bb⟩ := hs_total w true rb rb y y
  obtain ⟨d,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨k,dt⟩ := (an_group w).reversible.toProbeSum.total d t
  exact ⟨c,z,i,j,k,d,ab,xy,aa,bb,hs_diagonal_sum w aa bb h (hs_swap w h star)
    ab xy ij qp dt,ij,dt⟩

/-- The original and rotated diagonal contrasts, together with the
    common squared norm inferred from them. -/
def hs_diagonal_data (Q : X → X → Prop) (e o i x y t s n : X) :=
  hs_contrast Q e o e x e y t ∧
    (∃ v, am_mul Q e o i x v ∧ hs_contrast Q e o i v e y s) ∧
    hs_trace_norm Q e o t s n

theorem hs_diagonal_data_iff (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (h : hs_pair Q e o true e x e y q) (qp : am_star Q e o q p)
    (iq : am_mul Q e o i q r) :
    hs_diagonal_data Q e o i x y t s n ↔
      hs_trace Q e o q t ∧ hs_trace Q e o r s ∧ am_mul Q e o q p n := by
  have ri := ad_axis w ii
  have ie := am_one_right w ri
  constructor
  · rintro ⟨a,⟨v,iv,b⟩,g⟩
    have qt := (hs_contrast_iff w h).mp a
    have rs := (hs_contrast_iff w (hs_first w h ie iv iq)).mp b
    obtain ⟨l,ql,_⟩ := am_total w (hs_axis w h) p
    have ln := hs_trace_norm_unique w (hs_trace_norm_of w en ii ij unit qp ql iq qt rs) g
    exact ⟨qt,rs,am_move w ql am_refl am_refl ln⟩
  rintro ⟨qt,rs,qn⟩
  obtain ⟨v,iv,_⟩ := am_total w ri x
  exact ⟨(hs_contrast_iff w h).mpr qt,⟨v,iv,(hs_contrast_iff w (hs_first w h ie iv iq)).mpr rs⟩,
    hs_trace_norm_of w en ii ij unit qp qn iq qt rs⟩

theorem hs_diagonal_data_total (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e) (x y : X) :
    ∃ t s n, hs_diagonal_data Q e o i x y t s n := by
  obtain ⟨q,h⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨p,_,qp,_⟩ := am_star_total w (hs_axis w h)
  obtain ⟨n,qn,_⟩ := am_total w (hs_axis w h) p
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ii) q
  obtain ⟨t,qt⟩ := hs_trace_total w (hs_axis w h)
  obtain ⟨s,rs⟩ := hs_trace_total w (am_closed w iq (hs_axis w h))
  exact ⟨t,s,n,(hs_diagonal_data_iff w en ii ij unit h qp iq).mpr ⟨qt,rs,qn⟩⟩

#print axioms hs_contrast
#print axioms hs_diagonal_sum
#print axioms hs_contrast_iff
#print axioms hs_diagonal_data
#print axioms hs_diagonal_data_iff
#print axioms hs_diagonal_data_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
