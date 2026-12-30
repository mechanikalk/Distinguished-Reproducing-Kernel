import BZaOrbitBase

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {C' D' : X}

/-- Carry the displaced argument x+h through one multiplication.
    If j = ax+b and k = j+ah, then j(x+h) = kx + bh. -/
theorem bza_orbit_split (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hh : rc_count Q e o h) (xy : IntrinsicSum Q x h y)
    (ax : am_mul Q e o a x u) (ah : am_mul Q e o a h v)
    (ub : IntrinsicSum Q u b j) (jv : IntrinsicSum Q j v k)
    (jy : am_mul Q e o j y s) (kx : am_mul Q e o k x t) (bh : am_mul Q e o b h c) :
    IntrinsicSum Q t c s := by
  have grp := an_group w
  obtain ⟨_,_,xh⟩ := cd_mul w hx hh
  obtain ⟨_,uh,_⟩ := am_total w (am_closed w ax (cd_axis w hx)) h
  have vx := am_compose w ah (aq_comm w xh (cd_axis w hh)) (bhc_assoc w ax xh uh)
  obtain ⟨_,jx,_⟩ := am_total w (ad_axis w jy) x
  obtain ⟨_,jh,_⟩ := am_total w (ad_axis w jy) h
  exact defect_assoc w (ad_right w grp jv jx vx kx) (ad_right w grp ub uh bh jh)
    (ag_distrib w xy jx jh jy)

/-- The translated four coefficients evaluate to the unshifted
    cubic at the displaced argument, before any residue reduction. -/
theorem bza_orbit_expand (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hh : rc_count Q e o h) (hx : rc_count Q e o x)
    (xy : IntrinsicSum Q x h y)
    (qh : am_mul Q e o q h r) (rr : IntrinsicSum Q r r z) (zr : IntrinsicSum Q z r C')
    (ch : am_mul Q e o C' h j) (jk : IntrinsicSum Q j k D')
    (rh : am_mul Q e o r h α) (ak : IntrinsicSum Q α k β)
    (bh : am_mul Q e o β h γ) (gi : IntrinsicSum Q γ i E)
    (read : BZaEval Q e o q C' D' E x s) : BZaEval Q e o q o k i y s := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨a,l,n,u,t,qx,ac,lx,nd,ux,te⟩ := read
  have hr := count_mul w hq hh qh
  have hz := count_add w hr hr rr
  have hy := count_add w hx hh xy
  obtain ⟨b,hb,qy⟩ := cd_mul w hq hy
  have ar := ag_distrib w xy qx qh qy
  obtain ⟨m,az⟩ := add a z
  have hm := count_add w (count_mul w hq hx qx) hz az
  have br := defect_assoc w ar rr az
  have mr := defect_assoc w az zr ac
  obtain ⟨d,_,by'⟩ := cd_mul w hb hy
  obtain ⟨v,_,mx⟩ := cd_mul w hm hx
  have va := bza_orbit_split w hx hh xy qx qh ar br by' mx rh
  obtain ⟨g,dk⟩ := add d k
  have vb := az_rotate w va ak dk
  obtain ⟨_,_,zh⟩ := cd_mul w hz hh
  have zb := az_rotate w (ad_right w grp zr zh rh ch) ak jk
  obtain ⟨_,_,rx⟩ := cd_mul w hr hx
  obtain ⟨_,_,xh⟩ := cd_mul w hx hh
  have ah := am_compose w qx xh (bhc_assoc w qh (aq_comm w xh (cd_axis w hh)) rx)
  obtain ⟨_,_,mh⟩ := cd_mul w hm hh
  have gu := bp_grid w (ad_right w grp mr mx rx lx) (an_swap w zb) nd vb
    (ad_right w grp az ah zh mh)
  obtain ⟨l',gy,_⟩ := am_total w (an_sum_axis w (am_closed w mx (cd_axis w hx))
    (ad_axis w bh) vb) y
  have tg := bza_orbit_split w hx hh xy mx mh vb gu gy ux bh
  exact ⟨b,b,d,g,l',qy,(rc_add_zero w am_refl).mpr am_refl,by',dk,gy,defect_assoc w tg gi te⟩

#print axioms bza_orbit_split
#print axioms bza_orbit_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
