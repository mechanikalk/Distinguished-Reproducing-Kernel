import RHPolarConnectionForm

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

variable {sign : Bool}

/-- The normalized partial derivative θ(u) of B: q B = ε〈u,x〉.
    This quotient needs neither a logarithm nor a choice of branch. -/
def PolarConnectionLog (Q : X → X → Prop) (e o : X) (sign : Bool) (x u q : X) :=
  ∃ d a, hs_pair Q e o sign e x e x d ∧ ro_positive Q e o d ∧
    SignedProbe Q e o sign x u a ∧ am_mul Q e o q d a

theorem polar_connection_log_total (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) (u : X) :
    ∃ q, PolarConnectionLog Q e o sign x u q := by
  obtain ⟨a,ua⟩ := signed_total w sign x u
  obtain ⟨q,qd⟩ := ap_divide w (hs_axis w base) (signed_axis w ua) pd.2
  exact ⟨q,d,a,base,pd,ua,qd⟩

theorem polar_connection_log_axis (w : rw_marked Q e o f M D P)
    (lq : PolarConnectionLog Q e o sign x u q) : Aligned Q e q := by
  obtain ⟨_,_,_,_,_,qd⟩ := lq
  exact ad_axis w qd

theorem polar_connection_log_read (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d)
    (lq : PolarConnectionLog Q e o sign x u q) (ua : SignedProbe Q e o sign x u a) :
    am_mul Q e o q d a := by
  obtain ⟨_,_,base',_,ua',qd⟩ := lq
  exact am_move w qd am_refl (hs_unique w base' base) (signed_unique w ua' ua)

/-- The actual lift coefficient is the skew part of θ. This identity
    lets the same projection be differentiated by the linear rule. -/
theorem polar_connection_log (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (lq : PolarConnectionLog Q e o sign x u q) :
    PolarConnection Q e o sign x u p ↔ PolarConnectionPart Q e o q p := by
  obtain ⟨d,a,base,pd,ua,qd⟩ := lq
  have rd := hs_axis w base
  have forward {p : X} (h : PolarConnection Q e o sign x u p) :
      PolarConnectionPart Q e o q p := by
    obtain ⟨s,_,qs,_⟩ := am_star_total w (ad_axis w qd)
    obtain ⟨b,ub⟩ := signed_total w sign u x
    obtain ⟨_,ds,_⟩ := am_total w rd s
    have dq := aq_comm w qd rd
    have eb := am_star_congr w (ac_star_product w (hs_adjoint w base base) qs dq ds)
      (polar_connection_adjoint w ua ub) am_refl
    have db := am_move w ds am_refl am_refl eb
    obtain ⟨_,dp,_⟩ := am_total w rd p
    obtain ⟨c,pp⟩ := (an_group w).reversible.toProbeSum.total p p
    obtain ⟨_,dc,_⟩ := am_total w rd c
    obtain ⟨k,sc⟩ := (an_group w).reversible.toProbeSum.total s c
    obtain ⟨_,dk,_⟩ := am_total w rd k
    have eq := (an_group w).single (ag_distrib w sc db dc dk)
      (polar_connection_formula w base h ua ub dp (ag_distrib w pp dp dp dc))
    exact ⟨s,c,qs,pp,(ag_rows w am_refl am_refl ((am_cancel w pd.2 dk dq).mpr eq)).mp sc⟩
  refine ⟨forward,?_⟩
  intro hp
  obtain ⟨z,hz⟩ := polar_connection_total w pin base pd u
  have eq : p = z := pin (rw_exact pin (polar_connection_domain w base hz).2)
    (polar_connection_part_unique w hp (forward hz))
  cases eq
  exact hz

/-- Change of q = θ(u) when the base point moves along j. The defining
    equation is B r + (ε〈j,x〉+ε〈x,j〉) q = ε〈u,j〉. -/
def PolarConnectionChange (Q : X → X → Prop) (e o : X) (sign : Bool) (x u j q r : X) :=
  ∃ d a b c m n t, hs_pair Q e o sign e x e x d ∧
    SignedProbe Q e o sign x j a ∧ SignedProbe Q e o sign j x b ∧ IntrinsicSum Q a b c ∧
    am_mul Q e o d r m ∧ am_mul Q e o c q n ∧ SignedProbe Q e o sign j u t ∧
    IntrinsicSum Q m n t

theorem polar_connection_change_total (w : rw_marked Q e o f M D P)
    (lq : PolarConnectionLog Q e o sign x u q) (j : X) :
    ∃ r, PolarConnectionChange Q e o sign x u j q r := by
  obtain ⟨d,_,base,pd,_,_⟩ := lq
  obtain ⟨a,ja⟩ := signed_total w sign x j
  obtain ⟨b,jb⟩ := signed_total w sign j x
  obtain ⟨t,uj⟩ := signed_total w sign j u
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨n,cq,_⟩ := am_total w (an_sum_axis w (signed_axis w ja) (signed_axis w jb) ab) q
  obtain ⟨m,nm⟩ := (an_group w).reversible.onto n t
  obtain ⟨r,dr⟩ := divide_vector w (hs_axis w base) pd.2 m
  exact ⟨r,d,a,b,c,m,n,t,base,ja,jb,ab,dr,cq,uj,an_swap w nm⟩

/-- What remains after adding back the symmetric product θ(j)θ(u)
    is the signed tangent pairing already recovered from the chart. -/
theorem polar_connection_change (w : rw_marked Q e o f M D P)
    (lq : PolarConnectionLog Q e o sign x u q) (lk : PolarConnectionLog Q e o sign x j k)
    (kq : am_mul Q e o k q h) (change : PolarConnectionChange Q e o sign x u j q r)
    (metric : TangentPair Q e o sign x x u j z) (sg : hs_sign Q o sign z s) :
    IntrinsicSum Q r h s := by
  obtain ⟨d,a,b,c,m,n,t,base,ja,jb,ab,dr,cq,uj,mn⟩ := change
  obtain ⟨v,uv,vj⟩ := metric
  have nd : ¬ SameRow Q d o := fun eq => ((response_iff w).mp uv).1 ((hs_zero w base).mp eq)
  have rd := hs_axis w base
  obtain ⟨_,ua⟩ := signed_total w sign x u
  have qd := polar_connection_log_read w base lq ua
  have kd := polar_connection_log_read w base lk ja
  obtain ⟨_,ds,_⟩ := am_total w rd s
  obtain ⟨_,bq,_⟩ := am_total w (signed_axis w jb) q
  have metricSum := response_probed w base nd uv ua qd ⟨z,vj,sg⟩ jb uj ds bq
  obtain ⟨_,dh,_⟩ := am_total w rd h
  have aq := am_compose w (aq_comm w kd rd) kq dh
  have split := ad_right w (an_group w) ab aq bq cq
  obtain ⟨y,rh⟩ := (an_group w).reversible.toProbeSum.total r h
  obtain ⟨_,dy,_⟩ := am_total w rd y
  have yb := defect_assoc w (ag_distrib w rh dr dh dy) split mn
  have eq := (an_group w).cancel (an_swap w yb) (an_swap w metricSum) am_refl
  exact (ag_rows w am_refl am_refl ((am_cancel w nd dy ds).mpr eq)).mp rh

#print axioms PolarConnectionLog
#print axioms polar_connection_log_total
#print axioms polar_connection_log_axis
#print axioms polar_connection_log_read
#print axioms polar_connection_log
#print axioms PolarConnectionChange
#print axioms polar_connection_change_total
#print axioms polar_connection_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
