import OPRowDiamond

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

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

#print axioms op_row_cube_reading
#print axioms op_row_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
