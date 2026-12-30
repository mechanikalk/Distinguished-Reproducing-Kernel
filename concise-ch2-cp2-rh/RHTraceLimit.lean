import RHLineBound
import RHScalarNorm
import RHLoopRoots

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Write A = n+z+1 and A+d = n+1, so d is n times the local
    denominator evaluated at X = 1/n. At any finite shared-shift
    trace zero this cleared denominator is strictly positive. -/
theorem trace_denominator (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : PathTrace Q e o S K L z b o)
    (nz : IntrinsicSum Q n z j) (ja : IntrinsicSum Q j e a)
    (nu : IntrinsicSum Q n e u) (ad : IntrinsicSum Q a d u) :
    IntrinsicSum Q z d o ∧ ro_positive Q e o d := by
  have uz := defect_assoc w (an_swap w nu) nz (an_swap w ja)
  obtain ⟨p,pos,zp⟩ := trace_negative w pin hi eq k' l' rz path
  have pd := (an_group w).cancel (ro_back w uz zp) ad am_refl
  exact ⟨(ag_rows w am_refl pd am_refl).mp zp,
    ro_transport w pos.1 pd,fun zero => pos.2 (am_trans pd zero)⟩

/-- Every positive tolerance admits a genuine finite trace root r
    with 4 times its measured squared distance to s below that tolerance.
    The word and its length can change with the tolerance. -/
def TraceApproach (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (s : X) : Prop :=
  ∀ a, ro_positive Q e o a → ∃ r c z b d h m,
    Casimir Q e o r c ∧ IntrinsicSum Q c e z ∧ PathTrace Q e o S K L z b o ∧
    RadialGram Q e o true s r d ∧ IntrinsicSum Q d d h ∧ IntrinsicSum Q h h m ∧
    ro_less Q e o m a

theorem exact_approach (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (path : PathTrace Q e o S K L z b o) : TraceApproach Q e o S K L s := by
  obtain ⟨_,_,_,_,_,st,_⟩ := id cs
  obtain ⟨_,sn⟩ := scalar_norm w (ad_axis w st)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo : NormAt Q e o o o := ⟨o,am_star_zero,am_zero_left⟩
  exact fun _ pos => ⟨s,c,z,b,o,o,o,cs,shift,path,
    (compact_axis w pin sn sn (zero s).2 oo).mpr rfl,(zero o).1,(zero o).1,(ro_pos_iff w).mp pos⟩

/-- A limit of parameters of finite trace zeros is critical. This uses only
    measured neighborhoods and makes no completeness assumption. -/
theorem trace_closed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (near : TraceApproach Q e o S K L s) :
    Critical Q e o s := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨a,_,sa,as',_⟩ := am_star_total w rs
  obtain ⟨k,sk⟩ := total s a
  obtain ⟨c,ec⟩ := group.reversible.onto e k
  have sc := ro_difference w am_star_one (ap_star_add w sa as' sk (an_swap w sk)) ec
  rcases ro_cases w c with zero|ne
  · exact ⟨a,sa,(ag_rows w am_refl am_refl (am_rev ((rc_add_zero w zero).mp ec))).mp sk⟩
  obtain ⟨b,cc,_⟩ := am_total w (am_star_axis w sc) c
  have pb : ro_positive Q e o b := ⟨rr_norm w sc cc,fun hb => ((am_zero w cc).mp hb).elim ne ne⟩
  obtain ⟨r,_,_,_,d,h,m,cs,shift,path,dist,dd,hh,lt⟩ := near b pb
  have rt := (trace_line w pin hi eq k' l' cs shift path).2
  obtain ⟨_,sr,_⟩ := id rt
  have rr := am_star_axis w sr
  obtain ⟨x,rx⟩ := group.reversible.onto r s
  obtain ⟨_,sn⟩ := scalar_norm w rs
  obtain ⟨_,rn⟩ := scalar_norm w rr
  obtain ⟨_,xd⟩ := scalar_norm w (az_diff_axis w rr rs rx)
  have same := (compact_axis w pin sn rn rx xd).mp dist
  subst d
  obtain ⟨v,pv,bv⟩ := line_bound w sa ec sk rt rx xd cc dd hh
  obtain ⟨u,pu,mu⟩ := lt
  obtain ⟨j,vj⟩ := total v u
  have bj := az_rotate w bv vj mu
  exact ((ro_rise w pv pu vj).2 (group.cancel bj
    (group.reversible.toProbeSum.zero (ra_origin w) b).2 am_refl)).elim

#print axioms trace_denominator
#print axioms exact_approach
#print axioms trace_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
