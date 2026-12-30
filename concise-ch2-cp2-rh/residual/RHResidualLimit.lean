import RHResidualPass
import RHTraceLimit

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

/-- Compact distance gives the norm of the scalar difference as a row.
    The choice of a representative of that row plays no role. -/
theorem residual_distance (w : rw_marked Q e o f M D P)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qx : IntrinsicSum Q q x p) (xd : NormAt Q e o x d) :
    RadialGram Q e o true p q t ↔ SameRow Q t d := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have pp := norm_pair_axis w pn
  have qq := norm_pair_axis w qm
  obtain ⟨a,pq,_⟩ := ap_total w p q
  obtain ⟨b,qp,_⟩ := ap_total w q p
  obtain ⟨g,nm,_⟩ := am_total w pp.1 m
  have ab := axis_product w pn qm pq qp nm
  obtain ⟨_,i,nn,en,ii⟩ := signed_entry w true pp
  obtain ⟨_,j,mm,em,jj⟩ := signed_entry w true qq
  obtain ⟨_,k,aa,ea,kk⟩ := signed_entry w true pq
  obtain ⟨_,l,bb,eb,ll⟩ := signed_entry w true qp
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w ii) j
  obtain ⟨_,kl,_⟩ := am_total w (hs_axis w kk) l
  obtain ⟨_,sum⟩ := group.reversible.toProbeSum.total n m
  obtain ⟨_,cross⟩ := group.reversible.toProbeSum.total a b
  have gap := plane_gap w pp qq qx (norm_pair_axis w xd) pq qp sum cross
  have sd := plane_minor w pp.1 qq.1 pq.1 qp.1 nm ab (zero g).2 sum cross gap nn mm aa bb
    (show hs_sign Q o true d d from am_refl) en em ea eb ij kl (zero d).1
  apply (radial_gram_iff w ii jj kk ll ij kl).trans
  exact ⟨fun h => group.cancel h.2 sd am_refl,
    fun h => ⟨(radial_domain w ii jj ij).mpr (hs_affine_compact w p q),
      (ag_rows w am_refl (am_rev h) am_refl).mp sd⟩⟩

theorem residual_approach (w : rw_marked Q e o f M D P)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (path : PathTrace Q e o S K L z b o) : TraceApproach Q e o S K L s := by
  obtain ⟨_,_,_,_,_,st,_⟩ := id cs
  obtain ⟨_,sn⟩ := scalar_norm w (ad_axis w st)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo : NormAt Q e o o o := ⟨o,am_star_zero,am_zero_left⟩
  exact fun _ pos => ⟨s,c,z,b,o,o,o,cs,shift,path,
    (residual_distance w sn sn (zero s).2 oo).mpr am_refl,(zero o).1,(zero o).1,
    (ro_pos_iff w).mp pos⟩

/-- The existing measured approach criterion now uses row comparisons
    throughout, including the finite trace theorem and distance reading. -/
theorem residual_closed (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (near : TraceApproach Q e o S K L s) :
    Critical Q e o s := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨a,_,sa,as',_⟩ := am_star_total w rs
  obtain ⟨k,sk⟩ := total s a
  obtain ⟨c,ec⟩ := group.reversible.onto e k
  have sc := ro_difference w am_star_one (ap_star_add w sa as' sk (an_swap w sk)) ec
  rcases ro_cases w c with zero|ne
  · exact ⟨a,sa,(ag_rows w am_refl am_refl (am_rev ((rc_add_zero w zero).mp ec))).mp sk⟩
  obtain ⟨b,cc,_⟩ := am_total w (am_star_axis w sc) c
  have pb : ro_positive Q e o b := ⟨rr_norm w sc cc,fun hb => ((am_zero w cc).mp hb).elim ne ne⟩
  obtain ⟨r,_,_,_,d,h,m,cs,shift,path,dist,dd,hh,lt⟩ := near b pb
  obtain ⟨rr,_,rt⟩ := residual_trace w hi eq k' l' cs shift path am_refl
  obtain ⟨x,rx⟩ := group.reversible.onto r s
  obtain ⟨_,sn⟩ := scalar_norm w rs
  obtain ⟨_,rn⟩ := scalar_norm w rr
  obtain ⟨_,xd⟩ := scalar_norm w (az_diff_axis w rr rs rx)
  have same := (residual_distance w sn rn rx xd).mp dist
  have dbl := (ag_rows w same same am_refl).mp dd
  obtain ⟨v,pv,bv⟩ := line_bound w sa ec sk rt rx xd cc dbl hh
  obtain ⟨u,pu,mu⟩ := lt
  obtain ⟨j,vj⟩ := total v u
  have bj := az_rotate w bv vj mu
  exact ((ro_rise w pv pu vj).2 (group.cancel bj
    (group.reversible.toProbeSum.zero (ra_origin w) b).2 am_refl)).elim

#print axioms residual_distance
#print axioms residual_approach
#print axioms residual_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
