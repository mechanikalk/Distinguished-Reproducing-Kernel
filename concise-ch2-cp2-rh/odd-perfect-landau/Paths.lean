import Basis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Use the two diagonals at reciprocal marks and the same mixed pair
    to build an actual step. The input coordinates can be arbitrary. -/
theorem op_step_exists (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rz : Aligned Q e z) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (hp : PrimeEquation Q e o i p) (pq : am_mul Q e o p q b) (u h : X) :
    ∃ y j, PacketStep Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      z q u h b y j := by
  have cov := (residual_prime_iff w hi (fun _ => Iff.rfl) hq nq).mpr ⟨p,hp,pq⟩
  have nb := aq_live w pq hp.2.1 nq
  obtain ⟨x,_,_,_,qx,_⟩ := am_inverse w (gaussian_axis w hq) nq
  obtain ⟨y,_,_,_,by',_⟩ := am_inverse w (am_closed w pq (gaussian_axis w hq)) nb
  obtain ⟨r,_,_,_,pr,_⟩ := am_inverse w (ad_axis w pq) hp.2.1
  obtain ⟨t,rt,pt,_⟩ := am_star_total w (ad_axis w pq)
  obtain ⟨c,cc,_⟩ := (ac_total w x x).1
  obtain ⟨d,dd,_⟩ := (ac_total w y y).1
  obtain ⟨⟨k,kk,_⟩,l,ll,_⟩ := ac_total w x y
  obtain ⟨A,xx,_⟩ := ap_total w x x
  obtain ⟨B,yy,_⟩ := ap_total w y y
  obtain ⟨C,xy,_⟩ := ap_total w x y
  obtain ⟨a,zu,_⟩ := am_total w rz u
  obtain ⟨g,ha⟩ := (an_group w).reversible.toProbeSum.total h a
  obtain ⟨j,rg,_⟩ := am_total w (ad_axis w (am_reverse w pr)) g
  obtain ⟨v,tu,_⟩ := am_total w rt u
  obtain ⟨s,vj⟩ := (an_group w).reversible.toProbeSum.total v j
  exact ⟨s,j,t,r,a,g,v,⟨hq,cov,x,y,c,d,k,l,qx,by',cc,dd,kk,ll,
    ⟨x,x,y,A,C,cc,kk,ll,xx,xy,mixed_ratio w qx by' pq pt xx xy⟩,
    ⟨y,x,y,B,C,dd,kk,ll,yy,xy,mixed_inverse w qx by' pq pr yy xy⟩⟩,zu,ha,rg,tu,vj⟩

/-- In any realization the mixed reading has an inverse. Cancel that
    reading before transporting the two multipliers along equal rows. -/
theorem op_step_ratios (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pq : am_mul Q e o p q b)
    (edge : CellStep Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) q b t r) :
    am_star Q e o p t ∧ am_mul Q e o p r e := by
  obtain ⟨hq,_,x,y,c,d,k,l,qx,by',cx,dy,kx,lx,ht,hr⟩ := edge
  have hb := gaussian_mul w hi hp.1 hq pq
  obtain ⟨A,xx,_⟩ := ap_total w x x
  obtain ⟨B,yy,_⟩ := ap_total w y y
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨v,_,bv,_⟩ := am_star_total w (ad_axis w by')
  obtain ⟨s,qv,_⟩ := am_total w (ad_axis w qx) v
  have sa := inverse_mixed w qx by' bv qv xy
  have na := fun h => am_one_live w ((am_zero w sa).mpr (.inr h))
  have at' := residual_ratio w hi (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    hq hb qx by' cx kx lx xx xy ht
  have ar := residual_ratio w hi (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
    hq hb qx by' dy kx lx yy xy hr
  obtain ⟨u,_,pu,_⟩ := am_star_total w (ad_axis w pq)
  obtain ⟨g,_,_,_,pg,_⟩ := am_inverse w (ad_axis w pq) hp.2.1
  have ut := (am_cancel w na (mixed_ratio w qx by' pq pu xx xy) at').mpr am_refl
  have gr := (am_cancel w na (mixed_inverse w qx by' pq pg yy xy) ar).mpr am_refl
  exact ⟨am_star_move w pu am_refl ut,am_move w pg am_refl gr am_refl⟩

theorem op_step_scale (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    {U H : X} (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pq : am_mul Q e o p q b) (qu : am_mul Q e o q u U) (qh : am_mul Q e o q h H)
    (step : PacketStep Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o)
      z q u h b y j) :
    ∃ Y J, am_mul Q e o b y Y ∧ am_mul Q e o b j J ∧ NormStep Q e o z n U H Y J := by
  obtain ⟨t,r,a,d,v,edge,zu,ha,rd,tu,vj⟩ := step
  obtain ⟨pt,pr⟩ := op_step_ratios w hi hp pq edge
  exact packet_scale w (ad_axis w qu) pq pt pr pn qu qh zu ha rd tu vj

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Both equations use the same trace. Every path in this order
    gives the trace plus the last norm after scaling. -/
theorem op_row_via (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rz : Aligned Q e z) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (pq : am_mul Q e o p q b)
    (tr : PairTrace Q e o n m z t) :
    (∃ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h) ∧
    ∀ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h →
      ∃ Y, am_mul Q e o b x Y ∧ IntrinsicSum Q t m Y := by
  have pe := am_one_right w (gaussian_axis w hp.1)
  have qp := aq_comm w pq (gaussian_axis w hq.1)
  constructor
  · obtain ⟨u,h,fst⟩ := op_step_exists w hi rz (unit_one w hi).1 (am_one_live w) hp pe e e
    obtain ⟨x,j,snd⟩ := op_step_exists w hi rz hp.1 hp.2.1 hq qp u h
    exact ⟨x,j,u,h,fst,snd⟩
  rintro x h ⟨_,_,fst,snd⟩
  obtain ⟨_,_,pu,ph,one⟩ := op_step_scale w hi hp pn pe am_one_left am_one_left fst
  obtain ⟨Y,_,bx,_,two⟩ := op_step_scale w hi hq qm qp pu ph snd
  obtain ⟨_,_,_,_,_,nz,mz,ab,ez,cz,ld⟩ := tr
  have ba := aq_comm w ab (an_sum_axis w (norm_aligned w qm) rz mz)
  obtain ⟨_,cb,gd⟩ := two_formula w nz mz ba ez one two
  exact ⟨Y,bx,trace_offset w mz cb gd cz ld⟩

/-- For arbitrary realizations of the two orders at a given product,
    their unscaled amplitudes agree exactly when the norm rows agree. -/
theorem op_row_diamond (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rz : Aligned Q e z) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (pq : am_mul Q e o p q b) :
    ∃ t, Aligned Q e t ∧ PairTrace Q e o n m z t ∧ PairTrace Q e o m n z t ∧
      (∃ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h) ∧
      (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q b y k) ∧
      ∀ x h y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q b y k →
        (SameRow Q x y ↔ SameRow Q n m) ∧
        ∃ X' Y, am_mul Q e o b x X' ∧ am_mul Q e o b y Y ∧
          IntrinsicSum Q t m X' ∧ IntrinsicSum Q t n Y := by
  obtain ⟨a,ra,nz,_⟩ := ah_sum w (norm_aligned w pn) rz
  obtain ⟨d,rd,mz,_⟩ := ah_sum w (norm_aligned w qm) rz
  obtain ⟨c,ad,_⟩ := am_total w ra d
  obtain ⟨u,ru,ez,_⟩ := ah_sum w am_unit rz
  obtain ⟨l,rl,cz,_⟩ := ah_sum w (am_closed w ad rd) rz
  obtain ⟨t,rt,lu,_⟩ := ah_sum w rl ru
  have tr : PairTrace Q e o n m z t := ⟨a,d,c,u,l,nz,mz,ad,ez,cz,lu⟩
  have back := trace_swap w (norm_aligned w qm) rz tr
  obtain ⟨left,first⟩ := op_row_via w hi rz hp hq pn qm pq tr
  obtain ⟨right,last⟩ := op_row_via w hi rz hq hp qm pn (aq_comm w pq (gaussian_axis w hq.1)) back
  refine ⟨t,rt,tr,back,left,right,?_⟩
  intro x h y k path other
  obtain ⟨X',bx,tm⟩ := first x h path
  obtain ⟨Y,by',tn⟩ := last y k other
  refine ⟨?_,X',Y,bx,by',tm,tn⟩
  apply (am_cancel w (aq_live w pq hp.2.1 hq.2.1) bx by').trans
  exact ⟨fun rows => (an_group w).cancel tn tm (am_rev rows),
    fun nm => (an_group w).single tm ((ag_rows w am_refl nm am_refl).mp tn)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The supplied intermediate product gives a path. For any other
    realization, scale at that path's own intermediate mark and
    use the coefficients already present in the trace. -/
theorem op_row_cube_reading (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (rz : Aligned Q e z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (rl : NormAt Q e o r l)
    (pq : am_mul Q e o p q a) (ar : am_mul Q e o a r b) (tr : TripleTrace Q e o n m l z t) :
    CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p q r b n m l t := by
  have pe := am_one_right w (gaussian_axis w hp.1)
  have rq := gaussian_axis w hq.1
  have rr := gaussian_axis w hr.1
  refine ⟨tr,?_,?_⟩
  · obtain ⟨u,h,fst⟩ := op_step_exists w hi rz (unit_one w hi).1 (am_one_live w) hp pe e e
    obtain ⟨v,j,snd⟩ := op_step_exists w hi rz hp.1 hp.2.1 hq (aq_comm w pq rq) u h
    obtain ⟨y,k,third⟩ := op_step_exists w hi rz (gaussian_mul w hi hp.1 hq.1 pq)
      (aq_live w pq hp.2.1 hq.2.1) hr (aq_comm w ar rr) v j
    exact ⟨y,k,a,u,h,v,j,pq,ar,fst,snd,third⟩
  intro y k path
  obtain ⟨_,_,_,_,_,pq',ar',fst,snd,third⟩ := path
  obtain ⟨_,_,pu,ph,one⟩ := op_step_scale w hi hp pn pe am_one_left am_one_left fst
  obtain ⟨_,_,av,aj,two⟩ := op_step_scale w hi hq qm (aq_comm w pq' rq) pu ph snd
  obtain ⟨Y,_,by',_,three⟩ := op_step_scale w hi hr rl (aq_comm w ar' rr) av aj third
  have cy : ContinuantThree Q e o n m l z Y := by
    obtain ⟨A,H,B,I,C,J,d,s,_,j,_,u,g,nz,ae,mz,be,lz,ce,nr,mp,_,ds,_,qp,ru,_⟩ := tr
    exact ⟨A,H,B,I,C,J,d,s,j,u,g,nz,ae,mz,be,lz,ce,nr,mp,ds,qp,ru,
      continuant_three w one two three nz ae mz be lz ce nr mp ds qp ru⟩
  obtain ⟨x,c,v,mz,xe,lc,tv⟩ := triple_offset w tr cy
  exact ⟨Y,x,c,v,by',cy,mz,xe,lc,tv⟩

/-- All six orders reach the given endpoint with a single trace
    at any aligned shift, including when some factors coincide. -/
theorem op_row_cube (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (rz : Aligned Q e z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (rl : NormAt Q e o r l)
    (pq : am_mul Q e o p q a) (ar : am_mul Q e o a r b) :
    ∃ t, Aligned Q e t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p q r b n m l t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p r q b n l m t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q p r b m n l t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q r p b m l n t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z r p q b l n m t ∧
      CubeReading Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z r q p b l m n t := by
  have rp := gaussian_axis w hp.1
  have rq := gaussian_axis w hq.1
  have rr := gaussian_axis w hr.1
  obtain ⟨_,rp',_⟩ := am_total w rr p
  obtain ⟨_,rq',_⟩ := am_total w rr q
  have qp := aq_comm w pq rq
  have ra := aq_comm w ar rr
  have cq := am_compose w rp' pq ra
  have dp := am_compose w rq' qp ra
  obtain ⟨t,rt,t1,t2,t3,t4,t5,t6⟩ :=
    all_traces w (norm_aligned w pn) (norm_aligned w qm) (norm_aligned w rl) rz
  exact ⟨t,rt,op_row_cube_reading w hi rz hp hq hr pn qm rl pq ar t1,
    op_row_cube_reading w hi rz hp hr hq pn rl qm (aq_comm w rp' rp) cq t2,
    op_row_cube_reading w hi rz hq hp hr qm pn rl qp ar t3,
    op_row_cube_reading w hi rz hq hr hp qm rl pn (aq_comm w rq' rq) dp t4,
    op_row_cube_reading w hi rz hr hp hq rl pn qm rp' cq t5,
    op_row_cube_reading w hi rz hr hq hp rl qm pn rq' dp t6⟩

end

#print axioms op_step_exists
#print axioms op_step_ratios
#print axioms op_step_scale
#print axioms op_row_via
#print axioms op_row_diamond
#print axioms op_row_cube_reading
#print axioms op_row_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
