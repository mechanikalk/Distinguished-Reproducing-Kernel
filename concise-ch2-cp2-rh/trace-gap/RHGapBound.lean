import RHGapEstimate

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

/-- Uniform in the path and in the witnesses used to evaluate the
    parameter. The initial trace is two, so its normalized norm is two.
    The noninitial trace has normalized norm at least (d+d*)². -/
theorem gap_bound (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) :
    ∃ a d j x r, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
      am_star Q e o d j ∧ IntrinsicSum Q d j x ∧ am_mul Q e o x x r ∧
      ro_real_square Q e o r ∧ (SameRow Q r o ↔ Critical Q e o s) ∧
      ∀ c z y t l k h, Casimir Q e o s c → IntrinsicSum Q c e z →
        PathTrace Q e o S K L z y t → NormAt Q e o y l → IntrinsicSum Q e l k →
        NormAt Q e o t h →
        ro_positive Q e o l ∧
        ((IntrinsicSum Q e e t ∧ am_mul Q e o k t h) ∨
         ∃ E q, am_mul Q e o k r E ∧ ro_real_square Q e o q ∧ IntrinsicSum Q E q h) := by
  obtain ⟨a,d,j,x,r,sa,ad,dj,dx,xx,pr,line,sq⟩ := gap_parameter w rs
  have group := an_group w
  refine ⟨a,d,j,x,r,sa,ad,dj,dx,xx,pr,
    ⟨fun h => line.mp (((am_zero w xx).mp h).elim id id),
     fun h => (am_zero w xx).mpr (.inl (line.mpr h))⟩,?_⟩
  rintro c z y t l k h cs shift ⟨u,b,v,g,col,diag⟩ nl el tt
  rcases gap_estimate w hi eq k' l' cs shift (sq c z cs shift) dj dx xx line col diag tt with
    ⟨ye,_,_,_,_,two⟩|⟨l',k',E,q,nl',pl,_,el',kr,pq,Eq⟩
  · subst y
    have le' := norm_unique w nl ⟨e,am_star_one,am_one_left⟩
    have kt := group.single ((ag_rows w am_refl le' am_refl).mp el) two
    obtain ⟨_,tu,th⟩ := tt
    have ut := am_star_congr w tu (ap_star_add w am_star_one am_star_one two two) am_refl
    exact ⟨⟨ro_transport w (ro_unit w).1 (am_rev le'),
        fun h => am_one_live w (am_trans (am_rev le') h)⟩,.inl ⟨two,am_move w th (am_rev kt) ut am_refl⟩⟩
  have ll := norm_unique w nl' nl
  have kk := group.single ((ag_rows w am_refl ll am_refl).mp el') el
  exact ⟨⟨ro_transport w pl.1 ll,fun h => pl.2 (am_trans ll h)⟩,
    .inr ⟨E,q,am_move w kr kk am_refl am_refl,pq,Eq⟩⟩

/-- Choose the smaller of two positive scalars by the recovered order. -/
theorem gap_min (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b) :
    ∃ y u v, ro_positive Q e o y ∧ ro_real_square Q e o u ∧ ro_real_square Q e o v ∧
      IntrinsicSum Q y u a ∧ IntrinsicSum Q y v b := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨x,ax⟩ := group.reversible.onto a b
  rcases ro_trichotomy w (ro_difference w (ro_self w pa.1) (ro_self w pb.1) ax) with xo|px|⟨v,pv,xv⟩
  · exact ⟨a,o,x,pa,ro_zero,ro_transport w ro_zero (am_rev xo),(zero a).2,ax⟩
  · exact ⟨a,o,x,pa,ro_zero,px.1,(zero a).2,ax⟩
  exact ⟨b,v,o,pb,pv.1,ro_zero,ro_back w ax xv,(zero b).2⟩

/-- Adding a nonnegative amount to the normalized threshold cannot
    make a strictly smaller observation possible at the old threshold. -/
theorem gap_exclude (w : rw_marked Q e o f M D P)
    (pk : ro_real_square Q e o k) (pu : ro_real_square Q e o u)
    (yu : IntrinsicSum Q y u r) (ky : am_mul Q e o k y l) (kr : am_mul Q e o k r j)
    (pq : ro_real_square Q e o q) (jq : IntrinsicSum Q j q a) :
    ¬ ro_less Q e o a l := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨b,ku,_⟩ := am_total w (ad_axis w kr) u
  obtain ⟨v,bq⟩ := total b q
  have lv := az_rotate w (ag_distrib w yu ky ku kr) bq jq
  rintro ⟨z,pz,az⟩
  obtain ⟨m,vz⟩ := total v z
  have pm := ro_rise w (ro_add w (ro_product w pk pu ku) pq bq) pz vz
  exact pm.2 (group.cancel (az_rotate w lv vz az)
    (group.reversible.toProbeSum.zero (ra_origin w) l).2 am_refl)

#print axioms gap_bound
#print axioms gap_min
#print axioms gap_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
