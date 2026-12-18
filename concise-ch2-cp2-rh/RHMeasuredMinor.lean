import RHPlaneMinor
import RHPlaneGap
import RHRadialGram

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

variable {sign : Bool} {g h : X}

theorem signed_entry (w : rw_marked Q e o f M D P)
    (sign : Bool) (xy : ap_value Q e o x y a) :
    ∃ b c, hs_sign Q o sign a b ∧ IntrinsicSum Q e b c ∧ hs_pair Q e o sign e x e y c := by
  obtain ⟨b,neg⟩ := hs_sign_total w sign a
  obtain ⟨c,eb⟩ := (an_group w).reversible.toProbeSum.total e b
  exact ⟨b,c,neg,eb,(hs_affine w).mpr ⟨a,b,xy,neg,eb⟩⟩

theorem radial_domain (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x i) (yy : hs_pair Q e o sign e y e y j)
    (ij : am_mul Q e o i j r) :
    (¬ SameRow Q r o) ↔ ∃ q t, hs_read Q e o sign e x e y q t := by
  refine Iff.trans ?_ (hs_domain w am_unit am_unit).symm
  constructor
  · intro nr
    exact ⟨fun h => nr ((am_zero w ij).mpr (.inl ((hs_zero w xx).mpr h))),
      fun h => nr ((am_zero w ij).mpr (.inr ((hs_zero w yy).mpr h)))⟩
  rintro ⟨nx,ny⟩
  exact aq_live w ij (fun h => nx ((hs_zero w xx).mp h)) (fun h => ny ((hs_zero w yy).mp h))

/-- The three readings on each face recover area plus signed distance.
    The only domain restriction is that the original pair admits a reading. -/
theorem measured_minor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pp : ap_value Q e o p p n) (qq : ap_value Q e o q q m)
    (pq : ap_value Q e o p q a) (qp : ap_value Q e o q p b)
    (nm : am_mul Q e o n m g) (ab : am_mul Q e o a b h)
    (area : IntrinsicSum Q h z g) (qx : IntrinsicSum Q q x p) (xd : ap_value Q e o x x d)
    (du : hs_sign Q o sign d u) (zu : IntrinsicSum Q z u v) :
    RadialGram Q e o sign p q t ↔ (∃ i j, hs_read Q e o sign e p e q i j) ∧ t = v := by
  have group := an_group w
  obtain ⟨n',i,nn,en,ii⟩ := signed_entry w sign pp
  obtain ⟨m',j,mm,em,jj⟩ := signed_entry w sign qq
  obtain ⟨a',k,aa,ea,kk⟩ := signed_entry w sign pq
  obtain ⟨b',l,bb,eb,ll⟩ := signed_entry w sign qp
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w ii) j
  obtain ⟨s,kl,_⟩ := am_total w (hs_axis w kk) l
  obtain ⟨_,sum⟩ := group.reversible.toProbeSum.total n m
  obtain ⟨_,cross⟩ := group.reversible.toProbeSum.total a b
  have gap := plane_gap w pp qq qx xd pq qp sum cross
  have sv := plane_minor w pp.1 qq.1 pq.1 qp.1 nm ab area sum cross gap nn mm aa bb du
    en em ea eb ij kl zu
  have rv := az_diff_axis w (am_closed w kl (hs_axis w ll)) (am_closed w ij (hs_axis w jj)) sv
  have dom := radial_domain w ii jj ij
  apply (radial_gram_iff w ii jj kk ll ij kl).trans
  constructor
  · rintro ⟨nr,st⟩
    exact ⟨dom.mp nr,pin (rw_exact pin rv) (group.cancel st sv am_refl)⟩
  rintro ⟨hit,rfl⟩
  exact ⟨dom.mpr hit,sv⟩

/-- On the scalar axis the area vanishes. -/
theorem axis_measure (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qx : IntrinsicSum Q q x p) (xd : NormAt Q e o x d) (du : hs_sign Q o sign d u) :
    RadialGram Q e o sign p q t ↔ (∃ i j, hs_read Q e o sign e p e q i j) ∧ t = u := by
  have pp := norm_pair_axis w pn
  have qq := norm_pair_axis w qm
  obtain ⟨a,pq,_⟩ := ap_total w p q
  obtain ⟨b,qp,_⟩ := ap_total w q p
  obtain ⟨g,nm,_⟩ := am_total w pp.1 m
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact measured_minor w pin pp qq pq qp nm (axis_product w pn qm pq qp nm)
    (zero g).2 qx (norm_pair_axis w xd) du (zero u).1

theorem compact_axis (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qx : IntrinsicSum Q q x p) (xd : NormAt Q e o x d) :
    RadialGram Q e o true p q t ↔ t=d :=
  (axis_measure w pin pn qm qx xd (show hs_sign Q o true d d from am_refl)).trans
    ⟨fun h => h.2,fun h => ⟨hs_affine_compact w p q,h⟩⟩

/-- The compact reading at the origin recovers the diagonal on the
    entire plane, including the negative face's null directions. -/
theorem compact_diagonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    RadialGram Q e o true x o t ↔ ap_value Q e o x x t := by
  obtain ⟨n,xx,_⟩ := ap_total w x x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have eq := measured_minor (t := t) w pin xx (ap_zero w o) (ap_null w (ra_origin w) x)
    (ap_zero w x) (am_zero_right w xx.1) am_zero_left (zero o).1 (zero x).1 xx
    (show hs_sign Q o true n n from am_refl) (zero n).1
  constructor
  · intro h
    have tn := (eq.mp h).2
    subst t
    exact xx
  exact fun h => eq.mpr ⟨hs_affine_compact w x o,pin (rw_exact pin xx.1) (ap_unique w h xx)⟩

#print axioms signed_entry
#print axioms radial_domain
#print axioms measured_minor
#print axioms axis_measure
#print axioms compact_axis
#print axioms compact_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
