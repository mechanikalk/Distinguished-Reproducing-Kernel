import SignedComplement

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Three nonnull mutually perpendicular homogeneous vectors. -/
def hs_frame (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) :=
  (¬ hs_form Q e o sign A A o) ∧ (¬ hs_form Q e o sign B B o) ∧
  (¬ hs_form Q e o sign C C o) ∧ hs_form Q e o sign A B o ∧
  hs_form Q e o sign A C o ∧ hs_form Q e o sign B C o

/-- A vector perpendicular to the entire frame has both rows zero.
    No restriction on its own signed norm is needed. -/
theorem hs_frame_zero (w : rw_marked Q e o f M D P) (frame : hs_frame Q e o sign A B C)
    (ua : hs_form Q e o sign U A o) (ub : hs_form Q e o sign U B o)
    (uc : hs_form Q e o sign U C o) : SameRow Q U.1 o ∧ SameRow Q U.2 o := by
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frame
  obtain ⟨_,_,ax⟩ := hp_resolve w (hs_args w ua).2 A.2
  obtain ⟨_,_,by'⟩ := hp_resolve w (hs_args w ub).2 B.2
  obtain ⟨_,_,cz⟩ := hp_resolve w (hs_args w uc).2 C.2
  obtain ⟨_,_,uv⟩ := hp_resolve w (hs_args w ua).1 U.2
  obtain ⟨T,p,pol⟩ := hp_polar_total w sign ax by'
  have live := hp_live_pole w pol na nb ab
  obtain ⟨_,lc,ly⟩ := hp_complement w pol live cz
    (hs_swap w ac am_star_zero) (hs_swap w bc am_star_zero)
  obtain ⟨_,ku,kx⟩ := hp_complement w pol live uv ua ub
  obtain ⟨r,tc⟩ := hs_total w sign pol.2.2.1.1.1 cz.1.1 p C.2
  have nr : ¬ SameRow Q r o := fun h =>
    nc (hs_first w ((hs_zero w tc).mp h) lc ly (am_zero_right w (ad_axis w lc)))
  obtain ⟨_,kr,_⟩ := am_total w (ad_axis w ku) r
  have k0 := ((am_zero w kr).mp (hs_unique w (hs_first w tc ku kx kr) uc)).resolve_right nr
  exact ⟨(am_zero w ku).mpr (.inl k0),(am_zero w kx).mpr (.inl k0)⟩

theorem hs_frame_compare (w : rw_marked Q e o f M D P) (frame : hs_frame Q e o sign A B C)
    (ua : hs_form Q e o sign U A i) (va : hs_form Q e o sign V A i)
    (ub : hs_form Q e o sign U B j) (vb : hs_form Q e o sign V B j)
    (uc : hs_form Q e o sign U C k) (vc : hs_form Q e o sign V C k) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨a,da⟩ := g.reversible.onto V.1 U.1
  obtain ⟨x,dx⟩ := g.reversible.onto V.2 U.2
  have van := hs_frame_zero w frame (U := (a,x))
    (hs_minus_left w ua va da dx (zero i).2) (hs_minus_left w ub vb da dx (zero j).2)
    (hs_minus_left w uc vc da dx (zero k).2)
  exact ⟨g.single ((ag_rows w am_refl van.1 am_refl).mp da) (zero V.1).2,
    g.single ((ag_rows w am_refl van.2 am_refl).mp dx) (zero V.2).2⟩

/-- Evaluation on the three coordinate vectors recovers a, ε b, ε c. -/
theorem hs_basis_read (w : rw_marked Q e o f M D P) (sign : Bool)
    (ax : hp_coords Q e o f (a,b,c) x) (bj : hs_sign Q o sign b j)
    (ck : hs_sign Q o sign c k) :
    hs_form Q e o sign (a,x) (e,o) a ∧ hs_form Q e o sign (a,x) (o,e) j ∧
    hs_form Q e o sign (a,x) (o,f) k := by
  obtain ⟨ha,_,cf,sum⟩ := ax
  obtain ⟨xe,xf⟩ := ap_coordinates w sum cf ha.2.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact ⟨⟨e,a,o,o,am_star_one,am_one_right w ha.1,ap_null w (ra_origin w) x,zz,(zero a).2⟩,
    ⟨o,o,b,j,am_star_zero,am_zero_right w ha.1,xe,bj,(zero j).1⟩,
    ⟨o,o,c,k,am_star_zero,am_zero_right w ha.1,xf,ck,(zero k).1⟩⟩

theorem hs_basis_frame (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_frame Q e o sign (e,o) (o,e) (o,f) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  obtain ⟨n,en⟩ := hs_sign_total w sign e
  have nn : ¬ SameRow Q n o := fun h => am_one_live w ((hs_sign_zero w en).mp h)
  have ax : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have by' : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have cz : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  obtain ⟨aa,ab,ac⟩ := hs_basis_read w sign ax zz zz
  obtain ⟨_,bb,bc⟩ := hs_basis_read w sign by' en zz
  have cc := (hs_basis_read w sign cz zz en).2.2
  exact ⟨fun h => am_one_live w (hs_unique w aa h),fun h => nn (hs_unique w bb h),
    fun h => nn (hs_unique w cc h),ab,ac,bc⟩

/-- Every triple of scalar rows occurs as the three readings with the
    coordinate vectors on the left, by the adjoint identity. -/
theorem hs_basis_solve (w : rw_marked Q e o f M D P) (sign : Bool)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k) :
    ∃ A : X × X, Aligned Q e A.1 ∧ hs_form Q e o sign (e,o) A i ∧
      hs_form Q e o sign (o,e) A j ∧ hs_form Q e o sign (o,f) A k := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w ri
  obtain ⟨m,_,jm,_⟩ := am_star_total w rj
  obtain ⟨n,_,kn,_⟩ := am_star_total w rk
  obtain ⟨b,mb⟩ := hs_sign_total w sign m
  obtain ⟨c,nc⟩ := hs_sign_total w sign n
  have axes : hp_axes Q e (a,b,c) := ⟨am_star_axis w (am_star_rev w ia),
    hs_sign_axis w (am_star_axis w (am_star_rev w jm)) mb,
    hs_sign_axis w (am_star_axis w (am_star_rev w kn)) nc⟩
  obtain ⟨x,ax⟩ := hp_coords_total w axes
  obtain ⟨ai,aj,ak⟩ := hs_basis_read w sign ax (hs_reverse_sign w mb) (hs_reverse_sign w nc)
  exact ⟨(a,x),axes.1,hs_swap w ai (am_star_rev w ia),hs_swap w aj (am_star_rev w jm),
    hs_swap w ak (am_star_rev w kn)⟩

#print axioms hs_frame
#print axioms hs_frame_zero
#print axioms hs_frame_compare
#print axioms hs_basis_read
#print axioms hs_basis_frame
#print axioms hs_basis_solve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
