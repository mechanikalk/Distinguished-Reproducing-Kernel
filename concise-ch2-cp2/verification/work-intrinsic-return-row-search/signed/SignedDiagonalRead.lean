import SignedContrasts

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

/-- The projective readings can be calculated from diagonal data.
    First scale by the two lengths, then take the unit complement. -/
theorem hs_diagonal_measure (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (data : hs_diagonal_data Q e o i x y t s n)
    (aa : hs_pair Q e o true e x e x a) (bb : hs_pair Q e o true e y e y b)
    (ab : am_mul Q e o a b c) :
    hs_read Q e o true e x e y u v ↔ hs_div Q e o n c v ∧ IntrinsicSum Q u v e := by
  obtain ⟨q,h⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨p,g⟩ := hs_total w true am_unit am_unit y x
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ii) q
  have qn := ((hs_diagonal_data_iff w en ii ij unit h (hs_adjoint w h g) iq).mp data).2.2
  have nc := aq_live w ab
    (fun ao => am_one_live w ((hs_anisotropic w).mp ((hs_zero w aa).mp ao)).1)
    (fun bo => am_one_live w ((hs_anisotropic w).mp ((hs_zero w bb).mp bo)).1)
  constructor
  · rintro ⟨_,_,_,_,_,_,xx,yy,xy,yx,d,l,_,div,sum⟩
    have dc := am_congr w d ab (hs_unique w xx aa) (hs_unique w yy bb)
    have ln := am_congr w l qn (hs_unique w xy h) (hs_unique w yx g)
    have direct := (hs_div_exact w (am_closed w d (hs_axis w yy))
      (fun z => nc (am_trans (am_rev dc) z))).mp div
    exact ⟨(hs_div_exact w (am_closed w ab (hs_axis w bb)) nc).mpr
      (am_move w direct am_refl dc ln),sum⟩
  rintro ⟨div,sum⟩
  exact ⟨a,b,q,p,c,n,aa,bb,h,g,ab,qn,nc,div,sum⟩

/-- Read a candidate with two runs on self-adjoint rows. Both runs
    use the same norm and stop at a globally terminal depth. -/
def hs_diagonal_read (Q : X → X → Prop) (e o i j x y z : X) :=
  ∃ t s n u v b, hs_diagonal_data Q e o i x y t s n ∧
    hs_cut_trace Q e o t n u ∧ hs_cut_trace Q e o s n v ∧
    hs_trace Q e o z u ∧ am_mul Q e o j z b ∧ hs_trace Q e o b v

/-- For any name of the compact output, the two runs test the traces
    of that output and its rotation by the opposite turn. -/
theorem hs_output_traces (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (data : hs_diagonal_data Q e o i x y t s n)
    (h : ac_compact Q e o x y z) (jz : am_mul Q e o j z b) :
    (hs_cut_trace Q e o t n u ↔ hs_trace Q e o z u) ∧
    (hs_cut_trace Q e o s n v ↔ hs_trace Q e o b v) := by
  obtain ⟨q,xy,cube⟩ := (hs_compact w).mp h
  obtain ⟨p,_,qp,_⟩ := am_star_total w (hs_axis w xy)
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ii) q
  obtain ⟨⟨p',qp',qt⟩,⟨a,ra,rs⟩,qn⟩ :=
    (hs_diagonal_data_iff w en ii ij unit xy qp iq).mp data
  have rn := am_move w qn am_refl (am_star_congr w qp qp' am_refl) am_refl
  obtain ⟨l,jp,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  have rl := ac_star_product w ij qp iq jp
  have ra' := am_move w (aq_quad w unit qn iq jp am_one_left)
    am_refl (am_star_congr w rl ra am_refl) am_refl
  have im := (an_right w en (ad_axis w ii)).mpr (an_skew w en ii ij)
  exact ⟨hs_cut_trace_iff w qp' qt rn cube,
    hs_cut_trace_iff w ra rs ra' (hs_cube_product w ⟨m,ii,im⟩ cube iq jz)⟩

/-- The candidate need not have the right symmetries, contacts,
    fibre partition, orientation or even a preassigned scalar type. -/
theorem hs_diagonal_read_iff (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (ne : ¬ SameRow Q i j) :
    hs_diagonal_read Q e o i j x y z ↔ ac_compact Q e o x y z := by
  have rj := am_star_axis w (am_star_rev w ij)
  constructor
  · rintro ⟨t,s,n,u,v,b,data,tu,sv,zu,jz,bv⟩
    obtain ⟨a,k,_⟩ := (ac_total w x y).1
    obtain ⟨d,ja,_⟩ := am_total w rj a
    obtain ⟨ua,vd⟩ := hs_output_traces w en ii ij unit (u := u) (v := v) data k ja
    have az := hs_trace_separates w (am_star_rev w ij) (fun h => ne (am_rev h))
      (ua.mp tu) zu ja jz (vd.mp sv) bv
    exact (ac_move w am_refl am_refl az).1 k
  intro k
  obtain ⟨t,s,n,data⟩ := hs_diagonal_data_total w en ii ij unit x y
  have rz : Aligned Q e z := by
    obtain ⟨_,_,_,_,_,dd,dz⟩ := k
    exact am_closed w dz (am_closed w dd (ad_axis w dz))
  obtain ⟨b,jz,_⟩ := am_total w rj z
  obtain ⟨u,zu⟩ := hs_trace_total w rz
  obtain ⟨v,bv⟩ := hs_trace_total w (am_closed w jz rz)
  obtain ⟨ua,vd⟩ := hs_output_traces w en ii ij unit (u := u) (v := v) data k jz
  exact ⟨t,s,n,u,v,b,data,ua.mpr zu,vd.mpr bv,zu,jz,bv⟩

#print axioms hs_diagonal_measure
#print axioms hs_diagonal_read
#print axioms hs_output_traces
#print axioms hs_diagonal_read_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
