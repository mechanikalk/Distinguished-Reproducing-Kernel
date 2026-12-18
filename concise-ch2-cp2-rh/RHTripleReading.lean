import RHTripleTrace
import RHPairTrace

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

variable {h g : X}

/-- The identity component shared by the six orders exists for every
    triple of scalar norms and every scalar shift. -/
theorem triple_total (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (rl : Aligned Q e l) (rz : Aligned Q e z) :
    ∃ t, Aligned Q e t ∧ TripleTrace Q e o n m l z t := by
  obtain ⟨a,ra,nz,_⟩ := ah_sum w rn rz
  obtain ⟨p,rp,ae,_⟩ := ah_sum w ra am_unit
  obtain ⟨b,rb,mz,_⟩ := ah_sum w rm rz
  obtain ⟨q,rq,be,_⟩ := ah_sum w rb am_unit
  obtain ⟨c,rc,lz,_⟩ := ah_sum w rl rz
  obtain ⟨r,rr,ce,_⟩ := ah_sum w rc am_unit
  obtain ⟨d,nr,_⟩ := am_total w rn r
  obtain ⟨s,mp,_⟩ := am_total w rm p
  obtain ⟨v,lq,_⟩ := am_total w rl q
  obtain ⟨j,rj,ds,_⟩ := ah_sum w (am_closed w nr rr) (am_closed w mp rp)
  obtain ⟨k,rk,jv,_⟩ := ah_sum w rj (am_closed w lq rq)
  obtain ⟨u,qp,_⟩ := am_total w rq p
  obtain ⟨g,ru,_⟩ := am_total w rr u
  obtain ⟨t,kt⟩ := (an_group w).reversible.onto k g
  have rt := az_diff_axis w rk (am_closed w ru (am_closed w qp rp)) kt
  exact ⟨t,rt,a,p,b,q,c,r,d,s,v,j,k,u,g,nz,ae,mz,be,lz,ce,nr,mp,lq,ds,jv,qp,ru,an_swap w kt⟩

/-- Comparing the trace and the open three-step continuant leaves the
    last norm times the middle one-step amplitude. -/
theorem triple_offset (w : rw_marked Q e o f M D P)
    (tr : TripleTrace Q e o n m l z t) (path : ContinuantThree Q e o n m l z y) :
    ∃ b q v, IntrinsicSum Q m z b ∧ IntrinsicSum Q b e q ∧ am_mul Q e o l q v ∧
      IntrinsicSum Q t v y := by
  obtain ⟨a,p,b,q,c,r,d,s,v,j,k,u,g,nz,ae,mz,be,lz,ce,nr,mp,lq,ds,jv,qp,ru,tk⟩ := tr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,na,ap,mb,bq,lc,cr,nd,ms,ij,qu,rg,yg⟩ := path
  have group := an_group w
  have pp := group.single ((ag_rows w (group.single na nz) am_refl am_refl).mp ap) ae
  have qq := group.single ((ag_rows w (group.single mb mz) am_refl am_refl).mp bq) be
  have rr := group.single ((ag_rows w (group.single lc lz) am_refl am_refl).mp cr) ce
  have gg := am_congr w rg ru rr (am_congr w qu qp qq pp)
  have jj := group.single ((ag_rows w (am_congr w nd nr am_refl rr)
    (am_congr w ms mp am_refl pp) am_refl).mp ij) ds
  have yj := (ag_rows w am_refl jj gg).mp yg
  obtain ⟨x,tv⟩ := group.reversible.toProbeSum.total t v
  have jx := az_rotate w jv (an_swap w tv) (an_swap w tk)
  have xy := group.cancel jx (an_swap w yj) am_refl
  exact ⟨b,q,v,mz,be,lq,(ag_rows w am_refl am_refl xy).mp tv⟩

theorem all_traces (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (rl : Aligned Q e l) (rz : Aligned Q e z) :
    ∃ t, Aligned Q e t ∧ TripleTrace Q e o n m l z t ∧ TripleTrace Q e o n l m z t ∧
      TripleTrace Q e o m n l z t ∧ TripleTrace Q e o m l n z t ∧
      TripleTrace Q e o l n m z t ∧ TripleTrace Q e o l m n z t := by
  obtain ⟨t,rt,tr⟩ := triple_total w rn rm rl rz
  have a := triple_rotate w rn rm rl rz tr
  have b := triple_rotate w rm rl rn rz a
  exact ⟨t,rt,tr,triple_flip w rn rm rl rz tr,triple_flip w rm rl rn rz a,a,
    b,triple_flip w rl rn rm rz b⟩

variable {K L : X → X → X → Prop} {S : X → Prop}

/-- One ordering with its own output, and a check on every realization
    through the indicated two intermediate marks. -/
def CubeReading (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z p q r b n m l t : X) : Prop :=
  TripleTrace Q e o n m l z t ∧ (∃ y k, CubePath Q e o S K L z p q r b y k) ∧
  ∀ y k, CubePath Q e o S K L z p q r b y k →
    ∃ Y a c v, am_mul Q e o b y Y ∧ ContinuantThree Q e o n m l z Y ∧
      IntrinsicSum Q m z a ∧ IntrinsicSum Q a e c ∧ am_mul Q e o l c v ∧ IntrinsicSum Q t v Y

theorem cube_reading (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (rl : NormAt Q e o r l)
    (tr : TripleTrace Q e o n m l z t) (real : ∃ y k, CubePath Q e o S K L z p q r b y k) :
    CubeReading Q e o S K L z p q r b n m l t := by
  refine ⟨tr,real,?_⟩
  intro y k path
  obtain ⟨Y,by',cy⟩ := cube_formula w pin hi eq k' l' hp hq hr pn qm rl path
  obtain ⟨a,c,v,ma,ac,lv,tv⟩ := triple_offset w tr cy
  exact ⟨Y,a,c,v,by',cy,ma,ac,lv,tv⟩

/-- A common endpoint and a common scalar for all six orders. No
    inequality of primes or norms is required, so routes may coincide. -/
theorem cube_readings (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q) (hr : PrimeEquation Q e o i r)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (rl : NormAt Q e o r l) :
    ∃ b t, Aligned Q e t ∧
      CubeReading Q e o S K L z p q r b n m l t ∧ CubeReading Q e o S K L z p r q b n l m t ∧
      CubeReading Q e o S K L z q p r b m n l t ∧ CubeReading Q e o S K L z q r p b m l n t ∧
      CubeReading Q e o S K L z r p q b l n m t ∧ CubeReading Q e o S K L z r q p b l m n t := by
  obtain ⟨b,a1,a2,a3,a4,a5,a6⟩ := cube_orders w pin hi eq k' l' rz hp hq hr
  obtain ⟨t,rt,t1,t2,t3,t4,t5,t6⟩ :=
    all_traces w (norm_aligned w pn) (norm_aligned w qm) (norm_aligned w rl) rz
  exact ⟨b,t,rt,cube_reading w pin hi eq k' l' hp hq hr pn qm rl t1 a1,
    cube_reading w pin hi eq k' l' hp hr hq pn rl qm t2 a2,
    cube_reading w pin hi eq k' l' hq hp hr qm pn rl t3 a3,
    cube_reading w pin hi eq k' l' hq hr hp qm rl pn t4 a4,
    cube_reading w pin hi eq k' l' hr hp hq rl pn qm t5 a5,
    cube_reading w pin hi eq k' l' hr hq hp rl qm pn t6 a6⟩

#print axioms triple_total
#print axioms triple_offset
#print axioms all_traces
#print axioms cube_reading
#print axioms cube_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
