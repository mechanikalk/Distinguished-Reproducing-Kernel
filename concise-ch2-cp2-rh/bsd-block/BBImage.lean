import BAReturn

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
variable {K L : X → X → X → Prop} {A B R : X}

/-- The two readings of one row, with the unit shift in the first. -/
def BBPlane (Q : X → X → Prop) (e o f R x y : X) : Prop :=
  ∃ a, ap_value Q e o R e a ∧ IntrinsicSum Q e a x ∧ ap_value Q e o R f y

/-- Read the first compact label r and the midpoint m of the two
    transverse cubes. The difference z is fixed by m = 1 + 3v and
    v + z = r + Ax + B. The reciprocal includes its blank case. -/
def BBImage (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B R x z : X) : Prop :=
  ∃ r k l h d m i j q v s t u, K R e r ∧ K R f k ∧ L R f l ∧
    ac_recip Q e o h l ∧ IntrinsicSum Q h k d ∧ IntrinsicSum Q m m d ∧
    IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ am_mul Q e o j v q ∧
    IntrinsicSum Q e q m ∧ am_mul Q e o A x s ∧ IntrinsicSum Q r s t ∧
    IntrinsicSum Q t B u ∧ IntrinsicSum Q v z u

theorem bb_plane (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y) : ∃ R, BBPlane Q e o f R x y := by
  have grp := an_group w
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  obtain ⟨u,yf,_⟩ := am_total w ry f
  obtain ⟨R,au⟩ := grp.reversible.toProbeSum.total a u
  obtain ⟨re,rf⟩ := ap_coordinates w au yf (az_diff_axis w am_unit rx ea)
  exact ⟨R,a,re,ea,rf⟩

/-- Extract the transverse square from the observed pair of labels. -/
theorem bb_image_mid (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rf : ap_value Q e o R f y) (rk : K R f k) (rl : L R f l) :
    ∃ h d m i j q v, ac_recip Q e o h l ∧ IntrinsicSum Q h k d ∧
      IntrinsicSum Q m m d ∧ IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧
      am_mul Q e o j v q ∧ IntrinsicSum Q e q m ∧ am_mul Q e o y y v := by
  obtain ⟨n,h,neg,inv,bal⟩ := sight_cubic w kc lc rf rk rl
  obtain ⟨_,m,_,coords⟩ := fibre_extract bal
  obtain ⟨v,_,_,⟨i,j,q,two,three,yy,_,jv,eq,hd,md⟩,_⟩ := fibre_joint w neg coords
  obtain ⟨d,mm⟩ := (an_group w).reversible.toProbeSum.total m m
  exact ⟨h,d,m,i,j,q,v,inv,az_rotate w hd (an_swap w md) mm,mm,two,three,jv,eq,yy⟩

/-- The three observed labels recover the full signed difference,
    including at a pole of the partner. -/
theorem bb_image (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (plane : BBPlane Q e o f R x y) :
    BBImage Q e o f K L A B R x z ↔ BUError Q e o A B x y z := by
  obtain ⟨a,re,ea,rf⟩ := plane
  have grp := an_group w
  have cube : ∀ r, K R e r ↔ hs_cube Q e o x r := by
    intro r
    constructor
    · intro kr
      obtain ⟨_,read,shift⟩ := (kc _ _ _).mp kr
      obtain ⟨b,t,eb,bb,bt⟩ := hs_shift_move w shift (ap_unique w read re) am_refl
      have bx := grp.single eb ea
      exact ⟨t,am_move w bb bx bx am_refl,am_move w bt bx am_refl am_refl⟩
    rintro ⟨t,xx,xt⟩
    exact (kc _ _ _).mpr ⟨a,re,x,t,ea,xx,xt⟩
  constructor
  · rintro ⟨r,k,l,h,d,m,i,j,q,v,s,t,u,kr,rk,rl,inv,hk,mm,two,three,jv,eq,ax,rs,tb,vz⟩
    obtain ⟨_,_,_,_,_,_,_,inv',hk',mm',two',three',jv',eq',yy⟩ :=
      bb_image_mid w kc lc rf rk rl
    have hh := ac_recip_unique w (hs_inverse_flip w inv) (hs_inverse_flip w inv') am_refl
    have dd := grp.single ((ag_rows w hh am_refl am_refl).mp hk) hk'
    have qq := grp.cancel eq eq' (ri_half_unique w mm mm' dd)
    have ii := grp.single two two'
    have jj := grp.single ((ag_rows w ii am_refl am_refl).mp three) three'
    have nj := roc_live w (rc_succ (count_one w) two) three
    have vv := (am_cancel w nj jv (am_move w jv' (am_rev jj) am_refl am_refl)).mpr qq
    exact ⟨r,s,t,u,v,(cube r).mp kr,ax,rs,tb,am_move w yy am_refl am_refl (am_rev vv),vz⟩
  rintro ⟨r,s,t,u,v,xr,ax,rs,tb,yy,vz⟩
  obtain ⟨⟨k,ck,_⟩,l,cl,_⟩ := ac_total w R f
  have rk := (kc _ _ _).mpr ck
  have rl := (lc _ _ _).mpr cl
  obtain ⟨h,d,m,i,j,q,_,inv,hk,mm,two,three,jv,eq,yy'⟩ := bb_image_mid w kc lc rf rk rl
  exact ⟨r,k,l,h,d,m,i,j,q,v,s,t,u,(cube r).mpr xr,rk,rl,inv,hk,mm,two,three,
    am_move w jv am_refl (am_congr w yy' yy am_refl am_refl) am_refl,eq,ax,rs,tb,vz⟩

#print axioms BBPlane
#print axioms BBImage
#print axioms bb_plane
#print axioms bb_image_mid
#print axioms bb_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
