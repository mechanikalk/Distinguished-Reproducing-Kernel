import RHGapChange

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J U V W Y Z : X}

/-- The same positive tolerance tests both the compact squared distance
    to s and the trace norm divided by one plus the endpoint norm.
    The comparison is written without division. -/
def TraceDecay (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (s : X) : Prop :=
  ∀ b, ro_positive Q e o b → ∃ r c z y t l k h a n, Casimir Q e o r c ∧
    IntrinsicSum Q c e z ∧ PathTrace Q e o S K L z y t ∧
    NormAt Q e o y l ∧ IntrinsicSum Q e l k ∧ NormAt Q e o t h ∧
    am_mul Q e o k b a ∧ ro_less Q e o h a ∧
    RadialGram Q e o true s r n ∧ ro_less Q e o n b

/-- Nearby parameters and varying finite words may be used simultaneously.
    No word is required to have zero trace. -/
theorem gap_limit (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (near : TraceDecay Q e o S K L s) : Critical Q e o s := by
  obtain ⟨a,d,j,x,H,sa,ad,dj,dx,xx,ph,line,_⟩ := gap_bound w hi eq k' l' rs
  rcases ro_cases w H with zero|live
  · exact line.mp zero
  have group := an_group w
  obtain ⟨B,pB,cont⟩ := gap_continuity w rs sa ad dj dx xx ⟨ph,live⟩
  obtain ⟨two,ee⟩ := group.reversible.toProbeSum.total e e
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) ee
  obtain ⟨b,U,V,pb,pu,pv,bu,bv⟩ := gap_min w pB pt
  obtain ⟨r,c,z,y,t,l,k,h,A,n,cs,shift,path,nl,el,tt,kb,lt,dist,small⟩ := near b pb
  obtain ⟨_,_,_,_,_,prod,_⟩ := id cs
  have rr := ad_axis w prod
  obtain ⟨q,u,v,m,L,rq,qu,uv,um,mm,pl,_,all⟩ := gap_bound w hi eq k' l' rr
  obtain ⟨pos,est⟩ := all c z y t l k h cs shift path nl el tt
  have pk := ro_rise w pos.1 (ro_unit w) (an_swap w el)
  apply False.elim
  rcases est with ⟨et,kt⟩|⟨E,Y,kr,py,Ey⟩
  · have ktwo := am_move w kt am_refl (group.single et ee) am_refl
    exact gap_exclude w pk.1 pv bv kb ktwo ro_zero
      (group.reversible.toProbeSum.zero (ra_origin w) h).2 lt
  have low := gap_unscale w pk pb pl kr kb py Ey lt
  obtain ⟨_,pw,hh⟩ := cont r q u v m L n rr rq qu uv um mm dist
    (gap_raise w pu bu small) (gap_raise w pu bu low)
  exact pw.2 (group.cancel hh (group.reversible.toProbeSum.zero (ra_origin w) H).2 am_refl)

/-- The old approach by exact roots supplies the new comparison. -/
theorem gap_approach (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rs : Aligned Q e s) (near : TraceApproach Q e o S K L s) :
    TraceDecay Q e o S K L s := by
  intro b pb
  obtain ⟨r,c,z,y,n,h,m,cs,shift,path,dist,nn,hh,lt⟩ := near b pb
  obtain ⟨q,_,_,_,rq,prod,neg,twice,four⟩ := id cs
  have rr := ad_axis w prod
  have group := an_group w
  obtain ⟨d,qd⟩ := group.reversible.onto q r
  have dd := shift_square w rq prod neg twice four shift qd
  obtain ⟨u,j,v,g,col,_⟩ := id path
  have ny : ∃ l, NormAt Q e o y l := by
    rcases gap_columns w hi eq k' l' (am_closed w dd (ad_axis w dd)) col with
      ⟨ye,_⟩|⟨l,nl,_⟩
    · subst y
      exact ⟨e,e,am_star_one,am_one_left⟩
    exact ⟨l,nl⟩
  obtain ⟨l,nl⟩ := ny
  obtain ⟨k,el⟩ := group.reversible.toProbeSum.total e l
  have pk := ro_rise w (ro_diag w (norm_pair_axis w nl)) (ro_unit w) (an_swap w el)
  obtain ⟨a,kb,_⟩ := am_total w (am_star_axis w (ro_self w pk.1)) b
  have pa : ro_positive Q e o a := ⟨ro_product w pk.1 pb.1 kb,aq_live w kb pk.2 pb.2⟩
  obtain ⟨x,rx⟩ := group.reversible.onto r s
  obtain ⟨_,sn⟩ := scalar_norm w rs
  obtain ⟨_,rn⟩ := scalar_norm w rr
  obtain ⟨_,xn⟩ := scalar_norm w (az_diff_axis w rr rs rx)
  have same := (residual_distance w sn rn rx xn).mp dist
  have pn := ro_transport w (ro_diag w (norm_pair_axis w xn)) (am_rev same)
  exact ⟨r,c,z,y,o,l,k,o,a,n,cs,shift,path,nl,el,⟨o,am_star_zero,am_zero_left⟩,kb,
    (ro_pos_iff w).mp pa,dist,shell_below w nn pn (shell_below w hh (ro_add w pn pn nn) lt)⟩

#print axioms TraceDecay
#print axioms gap_limit
#print axioms gap_approach
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
