import CrossBase

/- Solve for both conjugate coordinates of the common neighbour.
   The sum of the two incidence equations determines the first.
   Once the second coordinate solves one equation, cancellation
   supplies the other. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times Pairing Opposite)
open PencilMoves (product_axis)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

variable {X : Type} {Q : X → X → Prop} {e f i j x y z u v a b : X}

theorem crossing_meet (h : Three Q e f i) (opp : Opposite Q e f e j)
    (dx : Plus Q e f x x u) (dy : Plus Q e f y y v) (sum : Plus Q e f x y z)
    (ga : Grid Q e f u e a) (gb : Grid Q e f v j b) (nz : ¬ Origin Q z) :
    ∃ c, Q a c ∧ Q b c := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have panel := panel_of_three h
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,rw,zw,_⟩ := p.divide s sum.1 nz gb.2.1
  obtain ⟨_,uw⟩ := p.product_exists r s ga.1 rw
  obtain ⟨_,vw⟩ := p.product_exists r s gb.1 rw
  obtain ⟨_,zz⟩ := p.sum_exists ho sum.1 sum.1
  have uv := Interpolation.crossed panel sum sum dx dy zz
  obtain ⟨_,prod⟩ := p.product_exists r s zz.1 rw
  have total := p.right_dist r s h.no_box uv uw vw prod
  have jj := p.right_dist r s h.no_box zz zw zw prod
  obtain ⟨_,first⟩ := p.solve ho (product_axis uw) gb.2.1
  have rt := ((panel.plus_iff _ _ _).mpr first).2.1
  obtain ⟨_,jt⟩ := p.product_exists r s gb.2.1 rt
  obtain ⟨_,zero,cancel⟩ := p.neg_one_mul r s h.no_box opp jt
  obtain ⟨_,second⟩ := p.sum_exists ho (product_axis vw) (product_axis jt)
  have both := Interpolation.crossed panel total cancel first second (p.plus_zero total.1 zero)
  have eq := p.cancel ho both jj
  obtain ⟨_,cw⟩ := p.conjugate_exists r rw
  obtain ⟨_,ct⟩ := p.conjugate_exists r rt
  obtain ⟨c,gc⟩ := p.make _ _ cw.2.1 ct.2.1
  have wc := p.conj_involutive r s h.no_box cw
  have tc := p.conj_involutive r s h.no_box ct
  have fst : Pairing Q e f a c j := ⟨_,_,_,_,_,_,_,_,ga,gc,wc,tc,uw,p.one_times rt,first⟩
  have snd : Pairing Q e f b c j := ⟨_,_,_,_,_,_,_,_,gb,gc,wc,tc,vw,jt,eq ▸ second⟩
  exact ⟨c,(h.edge_pairing fst).mpr opp,(h.edge_pairing snd).mpr opp⟩

#print axioms crossing_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
