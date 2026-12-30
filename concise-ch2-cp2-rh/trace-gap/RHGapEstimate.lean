import RHGapWeights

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
variable {A B C E F G H I J U V W Y Z : X}

/-- For noninitial columns the trace norm exceeds the squared
    trace of d times (1+the endpoint norm) by a nonnegative amount. No smallness or normalization
    of the columns is required. -/
theorem gap_estimate (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (dd : am_mul Q e o d d z) (dj : am_star Q e o d j)
    (dx : IntrinsicSum Q d j x) (xx : am_mul Q e o x x r)
    (line : SameRow Q x o ↔ Critical Q e o s)
    (col : Columns Q e o S K L z y u h v g) (diag : Diagonal Q u v g t)
    (tt : NormAt Q e o t a) :
    (y=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e ∧ IntrinsicSum Q e e t) ∨
    ∃ l k E q, NormAt Q e o y l ∧ ro_positive Q e o l ∧ Area Q e o u h v g l ∧
      IntrinsicSum Q e l k ∧ am_mul Q e o k r E ∧
      ro_real_square Q e o q ∧ IntrinsicSum Q E q a := by
  have rz := am_closed w dd (ad_axis w dd)
  rcases gap_pair w hi eq k' l' rz col diag with first|data
  · exact .inl first
  obtain ⟨l,k,b,m,p,f',c',nl,pl,area,el,tv,vv,zm,ep,lf,hf⟩ := data
  have pk := ro_rise w pl.1 (ro_unit w) (an_swap w el)
  obtain ⟨W,U,_,_,Y,I,H,L,pw,pu,_,_,_,_,zu,wy,wu,km,pL,ml⟩ :=
    gap_weights w pk vv zm ep lf hf
  obtain ⟨E,kr,_⟩ := am_total w (am_star_axis w (ro_self w pk.1)) r
  suffices lower : ∃ q, ro_real_square Q e o q ∧ IntrinsicSum Q E q a by
    obtain ⟨q,pq,eq'⟩ := lower
    exact .inr ⟨l,k,E,q,nl,pl,area,el,kr,pq,eq'⟩
  rcases ro_cases w m with mo|live
  · have vo := (ah_anisotropic w vv).mp mo
    have on := (residual_zero w cs shift ⟨U,W,Y,b,pu,pw,zu,wy,tv⟩ vo).2.2
    have zero := (am_zero w kr).mpr (.inr ((am_zero w xx).mpr (.inl (line.mpr on))))
    exact ⟨a,ro_diag w (norm_pair_axis w tt),an_swap w ((rc_add_zero w zero).mpr am_refl)⟩
  have rv := (gap_axes w col diag).2.1
  obtain ⟨B,nb⟩ := scalar_norm w tv.1
  have tm := gap_product w rv tt vv tv nb
  obtain ⟨n,dn,_⟩ := am_total w (ad_axis w dd) j
  obtain ⟨J,ir,_⟩ := am_total w (am_closed w wu (am_star_axis w (ro_self w pu))) r
  obtain ⟨_,_,_,_,_,_,pq,_,qj⟩ := residual_identity w pw pu dj dn dd dx xx zu wy nb wu ir
  have sx := ap_star_add w dj (am_star_rev w dj) dx (an_swap w dx)
  exact gap_cancel w ⟨ro_diag w vv,live⟩ ⟨x,sx,xx⟩ pL pq km kr ml ir tm qj

/-- At a fixed scalar s, choose the complement a and d=s−a once.
    Every witness for the Casimir and shifted parameter gives d²,
    even when the names of those witnesses vary between words. -/
theorem gap_parameter (w : rw_marked Q e o f M D P) (rs : Aligned Q e s) :
    ∃ a d j x r, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      am_star Q e o d j ∧ IntrinsicSum Q d j x ∧ am_mul Q e o x x r ∧
      ro_real_square Q e o r ∧ (SameRow Q x o ↔ Critical Q e o s) ∧
      ∀ c z, Casimir Q e o s c → IntrinsicSum Q c e z → am_mul Q e o d d z := by
  have group := an_group w
  obtain ⟨a,sa⟩ := group.reversible.onto s e
  obtain ⟨d,ad⟩ := group.reversible.onto a s
  have rd := az_diff_axis w (az_diff_axis w rs am_unit sa) rs ad
  obtain ⟨j,_,dj,_⟩ := am_star_total w rd
  obtain ⟨x,dx⟩ := group.reversible.toProbeSum.total d j
  have sx := ap_star_add w dj (am_star_rev w dj) dx (an_swap w dx)
  obtain ⟨r,xx,_⟩ := am_total w (am_star_axis w sx) x
  refine ⟨a,d,j,x,r,sa,ad,dj,dx,xx,⟨x,sx,xx⟩,residual_line w rs sa ad dj dx,?_⟩
  rintro c z ⟨t,_,_,_,st,prod,neg,twice,four⟩ shift
  exact shift_square w st prod neg twice four shift
    ((ag_rows w (group.cancel sa st am_refl) am_refl am_refl).mp ad)

#print axioms gap_estimate
#print axioms gap_parameter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
