import ReleaseReturn

/-! The compact radius and the saturation weight from a diagonal readout.
Here q and t are the actual quadrance and spread from the origin.
The shell computation is an algebraic identity. No measure, logarithm
or temperature trajectory is presumed. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x n q t h c d a : X}

/-- Multiplying the diagonal h³ and the shell h³−h² by t³ yields
    the geometric unit and the quadrance respectively. -/
theorem cancel_shell (p : Spine Q e f o) (ab : Abelian Q e f)
    (height : Plus Q e f e n h) (inv : Times Q e f h t e)
    (ratio : Times Q e f n t q) (sq : Times Q e f h h c) (cu : Times Q e f c h d) :
    ∃ b w j, Times Q e f t t b ∧ Times Q e f b t w ∧ Times Q e f d w e ∧
      Plus Q e f c j d ∧ Times Q e f j w q ∧ Times Q e f c w t := by
  have rt := (product_axes inv).2
  obtain ⟨b,tt⟩ := p.product rt rt
  obtain ⟨w,bt⟩ := p.product (product_axis tt) rt
  obtain ⟨j,cn⟩ := p.product (product_axis sq) (product_axes ratio).1
  have dt := p.inverse_undo_right inv cu
  have ct := p.inverse_undo_right inv sq
  have dw := mul_chain p (mul_chain p dt tt ct) bt inv
  have cw := mul_chain p (mul_chain p ct tt inv) bt (p.unit_left rt)
  have cj := p.left_dist height (p.unit_right (product_axis sq)) cn cu
  exact ⟨b,w,j,tt,bt,dw,cj,p.associate (ab cn) cw ratio,cw⟩

/-- The compact metric gives t = 1/(1+n), q = n t for n = ⟨x,x⟩.
    In particular t > 0, q < 1 and d t³ = 1. -/
theorem saturation (r : ReturnsAt K e f o) (k : K x x d) :
    let Q := Links K
    ∃ q t n h c b w j, Projective.metric Q e true o x q t ∧
      Plus Q e f q t e ∧ SquareValue Q e f q ∧ SquareValue Q e f t ∧
      (¬ Origin Q t) ∧ NormLess Q e q e ∧
      Projective.pairing Q e x x n ∧ Plus Q e f e n h ∧
      Times Q e f h t e ∧ Times Q e f n t q ∧
      Times Q e f h h c ∧ Times Q e f c h d ∧
      Times Q e f t t b ∧ Times Q e f b t w ∧ Times Q e f d w e ∧
      Plus Q e f c j d ∧ Times Q e f j w q ∧ Times Q e f c w t := by
  intro Q
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry r
  obtain ⟨q,t,metric,_⟩ := (signed_domains p anc o x).1
  obtain ⟨h,form,cube⟩ := (ag _ _ _).mp k
  obtain ⟨n,pair,add⟩ := form
  have height := (p.incidence.projective_plus p.moves _ _ _).mp add
  have inv := (base_spread p anc (x:=x) (u:=h) ⟨n,pair,add⟩).mp
    (show Projective.spread Q e true o x t from ⟨q,metric⟩)
  obtain ⟨st,nt,ratio⟩ := compact_ratio p anc (unit_central ab) pair metric
  have sqQ := square_product p (unit_central ab) (diagonal_square p anc pair) st ratio
  have tq := p.right_dist height (p.unit_left (product_axes inv).2) ratio inv
  have qt := (Seed.moves p.incidence p.moves).commute p.origin tq
  have lt : NormLess Q e q e :=
    ⟨(norm_test p anc _ _).mpr ⟨t,st,qt⟩,(norm_strict p qt).mpr nt⟩
  obtain ⟨c,hh,ch⟩ := (show Cube Q e h d from cube)
  have sq := (p.incidence.projective_times p.moves _ _ _).mp hh
  have cu := (p.incidence.projective_times p.moves _ _ _).mp ch
  obtain ⟨b,w,j,tail⟩ := cancel_shell p ab height inv ratio sq cu
  exact ⟨q,t,n,h,c,b,w,j,metric,qt,sqQ,st,nt,lt,pair,height,inv,ratio,sq,cu,tail⟩

/-- A point that is itself a diagonal output has norm square at least
    one. Its saturated shell factor q is at least its complement t. -/
theorem returned_half (r : ReturnsAt K e f o) (k : K a a x)
    (metric : Projective.metric (Links K) e true o x q t) :
    NormBelow (Links K) e f t q := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry r
  obtain ⟨_,_,aa,_⟩ := pair_value p a a
  obtain ⟨y,_,out,_,ey,_,sy⟩ := Growth.cube_above p anc ab aa
  obtain rfl := datum_functional r.datum _ _ _ _ k ((ag _ _ _).mpr out)
  have hy := norm_square_fixed p sy
  obtain ⟨_,yy⟩ := p.product hy.1 hy.1
  have cent : NormsCentral (Links K) e f := unit_central ab
  have yn := norm_mul p cent sy (p.unit_right hy.1) yy ey
  obtain ⟨st,_,qt⟩ := compact_ratio p anc cent (line_pair p hy.1 hy yy) metric
  exact norm_mul p cent st (p.unit_right (product_axes qt).2) (ab qt) (norm_trans p anc ey yn)

#print axioms cancel_shell
#print axioms saturation
#print axioms returned_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
