import RHPacketTrace
import RHGramRoot
import RHCurvatureReturn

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

/-- First-order coefficients at a real formal parameter. The constant
    equations are r² = B and r N = (1,x), with N a unit lift. The
    linear equations are r t + r t = dB and t N + r V = (0,u).
    The signed form has leading entry +1 on both charts. -/
def PolarConnectionJet (Q : X → X → Prop) (e o : X) (sign : Bool)
    (x u : X) (N V : X × X) :=
  ∃ r t a b c m i j k l,
    DiagonalRoot Q e o (hs_form Q e o sign) (e,x) r ∧
    hs_smul Q e o r N (e,x) ∧ hs_form Q e o sign N N e ∧
    hs_form Q e o sign (o,u) (e,x) a ∧ hs_form Q e o sign (e,x) (o,u) b ∧
    IntrinsicSum Q a b c ∧ am_mul Q e o r t m ∧ IntrinsicSum Q m m c ∧
    am_mul Q e o t N.1 i ∧ am_mul Q e o t N.2 j ∧
    am_mul Q e o r V.1 k ∧ am_mul Q e o r V.2 l ∧
    IntrinsicSum Q i k o ∧ IntrinsicSum Q j l u

/-- Evaluate the lift velocity against the unit lift. -/
def PolarConnection (Q : X → X → Prop) (e o : X) (sign : Bool) (x u p : X) :=
  ∃ N V, PolarConnectionJet Q e o sign x u N V ∧ hs_form Q e o sign V N p

theorem polar_connection_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (base : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d) (u : X) :
    ∃ p, PolarConnection Q e o sign x u p := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,N,root,scale,unit⟩ :=
    gram_unit_representative (sign:=sign) (A:=(e,x)) w pin ⟨d,base,pd⟩
  obtain ⟨d',base',pr,rr⟩ := root
  have ar := ad_axis w rr
  obtain ⟨a,ux⟩ := hs_total w sign (am_null w) am_unit u x
  obtain ⟨b,xu⟩ := hs_total w sign am_unit (am_null w) x u
  obtain ⟨c,ab⟩ := add a b
  have rc := an_sum_axis w (hs_axis w ux) (hs_axis w xu) ab
  obtain ⟨two,ee⟩ := add e e
  have r2 := an_sum_axis w am_unit am_unit ee
  obtain ⟨m,m2⟩ := ap_divide w r2 rc (ri_two_live w ee)
  have mm := (ri_double w ee).mp (aq_comm w m2 r2)
  obtain ⟨t,tr⟩ := ap_divide w ar (ad_axis w m2) pr.2
  obtain ⟨i,ti,_⟩ := am_total w (ad_axis w tr) N.1
  obtain ⟨j,tj,_⟩ := am_total w (ad_axis w tr) N.2
  obtain ⟨k,ik⟩ := (an_group w).reversible.onto i o
  obtain ⟨l,jl⟩ := (an_group w).reversible.onto j u
  have rk := az_diff_axis w (am_closed w ti (hs_args w unit).1) (am_null w) ik
  obtain ⟨v,vr⟩ := ap_divide w ar rk pr.2
  obtain ⟨z,rz⟩ := divide_vector w ar pr.2 l
  obtain ⟨p,vn⟩ := hs_total w sign (ad_axis w vr) (hs_args w unit).1 z N.2
  exact ⟨p,N,(v,z),⟨r,t,a,b,c,m,i,j,k,l,⟨d',base',pr,rr⟩,scale,unit,ux,xu,ab,
    aq_comm w tr ar,mm,ti,tj,aq_comm w vr ar,rz,ik,jl⟩,vn⟩

theorem polar_connection_domain (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (h : PolarConnection Q e o sign x u p) :
    ro_positive Q e o d ∧ Aligned Q e p := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,⟨_,base',pr,rr⟩,_⟩,vn⟩ := h
  exact ⟨ro_times w pr pr (am_move w rr am_refl am_refl (hs_unique w base' base)),
    hs_axis w vn⟩

theorem polar_connection_probe (w : rw_marked Q e o f M D P)
    (h : SignedProbe Q e o sign x u a) : hs_pair Q e o sign o u e x a := by
  obtain ⟨i,v,sg⟩ := h
  exact ⟨e,o,i,a,am_star_one,am_zero_left,v,sg,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1⟩

theorem polar_connection_adjoint (w : rw_marked Q e o f M D P)
    (ua : SignedProbe Q e o sign x u a) (ub : SignedProbe Q e o sign u x b) :
    am_star Q e o a b := by
  obtain ⟨_,ux,sa⟩ := ua
  obtain ⟨_,xu,sb⟩ := ub
  exact hs_sign_star w (ah_symmetric w ux xu) sa sb

/-- Pair t N + r V with r N. The two summands give r t and B α.
    Removing the radial contribution exhibits B α as the displacement
    from the midpoint of the two conjugate probes. -/
theorem polar_connection_midpoint (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (h : PolarConnection Q e o sign x u p)
    (ua : SignedProbe Q e o sign x u a) (ub : SignedProbe Q e o sign u x b)
    (dp : am_mul Q e o d p n) :
    ∃ m, IntrinsicSum Q m n a ∧ IntrinsicSum Q b n m := by
  obtain ⟨N,V,⟨r,t,a',b',c,m,i,j,k,l,⟨_,base',pr,rr⟩,scale,unit,ux,xu,ab,
    rt,mm,ti,tj,rk,rl,ik,jl⟩,vn⟩ := h
  have rr' := am_move w rr am_refl am_refl (hs_unique w base' base)
  obtain ⟨z,rp,_⟩ := am_total w (ad_axis w rr) p
  obtain ⟨_,rz,_⟩ := am_total w (ad_axis w rr) z
  have rn := am_move w rz am_refl am_refl (am_rev (am_assoc w rr' rp dp rz))
  have one := hs_second w (hs_first w unit ti tj (am_one_right w (ad_axis w ti)))
    (ro_self w pr.1) scale.1 scale.2 rt
  have two := hs_second w (hs_first w vn rk rl rp) (ro_self w pr.1) scale.1 scale.2 rn
  obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total m n
  have first := polar_connection_probe w ua
  have second := hs_swap w first (polar_connection_adjoint w ua ub)
  have mn := (ag_rows w am_refl am_refl (hs_unique w (hs_add w one two ik jl sum) first)).mp sum
  have ab' := (ag_rows w (hs_unique w ux first) (hs_unique w xu second) am_refl).mp ab
  obtain ⟨_,bn⟩ := (an_group w).reversible.toProbeSum.total b n
  have eq := (an_group w).cancel (az_rotate w mn (an_swap w bn) ab') mm am_refl
  exact ⟨m,mn,(ag_rows w am_refl am_refl eq).mp bn⟩

#print axioms PolarConnectionJet
#print axioms PolarConnection
#print axioms polar_connection_total
#print axioms polar_connection_domain
#print axioms polar_connection_probe
#print axioms polar_connection_adjoint
#print axioms polar_connection_midpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
