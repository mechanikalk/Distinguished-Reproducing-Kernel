import NativeFlowBase

/-! On a radial row the second coordinate can be chosen to have norm
(1 + N(x))w. The off-diagonal compact form then equals the first
diagonal, and the second diagonal scales it by (1 + w). -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Pairing Plus Times)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c q t w : X}
variable (h : Three Q e f i)
include h

private theorem same_first (rx : Radial Q e x) (nx : NormGraph Q e f x a)
    (g : Grid Q e f x z y) : Pairing Q e f x y a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,cz⟩ := p.conjugate_exists r g.2.1
  have add := p.plus_zero (norm_output nx) ho
  obtain ⟨_,cx,n⟩ := nx
  exact ⟨_,_,_,_,_,_,_,_,p.on_axis rx ho,g,cx,cz,h.drawing_comm n,
    CodeDraw.zero_times h ho cz.2.1,add⟩

private theorem scaled_diagonal (reach : ReachedStep Q e f i)
    (xx : SignedForm Q e f true x x a) (xy : SignedForm Q e f true x y a)
    (yy : SignedForm Q e f true y y c) (ab : Times Q e f a b c)
    (inv : Times Q e f b t e) (qt : Plus Q e f q t e) :
    Metric Q e f true x y q t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ca := h.fixed_form xx
  have rt := ((p.vertical ho).mpr qt).axes.2.1
  have hb : Radial Q e b := by obtain ⟨_,_,g,_⟩ := inv; exact g.1
  obtain ⟨_,aa⟩ := p.product_exists r pr ca.1 ca.1
  obtain ⟨d,aab⟩ := p.product_exists r pr (product_axis aa) hb
  obtain ⟨_,ac⟩ := p.product_exists r pr ca.1 (product_axis ab)
  have den : Denominator Q e f true x y d :=
    ⟨_,xx,_,yy,(p.mul_assoc r pr h.no_box aa ab aab ac).symm ▸ ac⟩
  obtain ⟨_,den',nz⟩ := reached_compact h reach x y
  have nd : ¬ Origin Q d := p.denominator_unique r pr den' den ▸ nz
  obtain ⟨u,ru,_,di,_⟩ := p.right_inverse r pr (product_axis aab) nd
  obtain ⟨_,dt⟩ := p.product_exists r pr (product_axis aab) rt
  have eq := p.mul_assoc r pr h.no_box aab inv dt (p.times_one r (product_axis aa))
  obtain ⟨_,v⟩ := p.product_exists r pr ru (product_axis aa)
  have val := p.undo r pr h.no_box (h.drawing_comm di) (eq ▸ dt) v
  exact ⟨d,den,u,di,_,xy,_,ca,_,aa,val.symm ▸ h.drawing_comm v,p.commute ho qt⟩

theorem axis_row (reach : ReachedStep Q e f i) (rx : Radial Q e x)
    (nw : Represented Q e f w) (inc : Plus Q e f e w b) (inv : Times Q e f b t e)
    (qt : Plus Q e f q t e) : ∃ y, Metric Q e f true x y q t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,nx⟩ := norm_of_axis h rx
  obtain ⟨u,base⟩ := p.sum_exists ho (.inl rfl) (norm_output nx)
  have unit := (reached_step_iff h).mp reach a u ⟨x,nx⟩ base
  obtain ⟨_,uw⟩ := p.product_exists r pr base.1 ((p.vertical ho).mpr inc).axes.2.1
  obtain ⟨z,nz⟩ := represented_product h unit nw uw
  obtain ⟨y,g⟩ := p.make x z rx (norm_input nz)
  obtain ⟨_,ub⟩ := p.product_exists r pr base.1 inc.1
  obtain ⟨_,sum⟩ := p.sum_exists ho (norm_output nx) (norm_output nz)
  have step := p.left_dist r pr h.no_box inc (p.times_one r base.1) uw ub
  have xx := (projective_pairing h _ _ _).mp ((axis_pair_iff h rx).mpr nx)
  exact ⟨y,scaled_diagonal h reach ⟨_,xx,base⟩ ⟨_,same_first h rx nx g,base⟩
    ⟨_,h.norm_pairing g nx nz sum,p.regroup r pr h.no_box base sum step⟩ ub inv qt⟩

#print axioms axis_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
