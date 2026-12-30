import ChangeScalar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q M D P : X → X → Prop} {R M' D' P' : Y → Y → Prop}
variable {T : X → Y → Prop} {e o f x y k : X} {E O F u v : Y}

/-- At a marked unit contact is the unit level of the scalar reading. -/
theorem cc_pair_is_one (ee : Q e e) (h : ap_value Q e o x y k) :
    Q x y ↔ SameRow Q k e := by
  apply (ap_contact h).trans
  constructor
  · intro hit
    exact (frame_direction.mpr h.1).resolve_right (fun apart => apart ⟨e,ee,hit⟩)
  intro same
  exact (same e).mpr ee

/-- Relate two points when a single scalar correspondence relates both
    coordinates. The vertical products themselves need no identification. -/
def cc_vector (Q : X → X → Prop) (e o f : X) (R : Y → Y → Prop) (E O F : Y)
    (T : X → Y → Prop) (x : X) (y : Y) : Prop :=
  ∃ a b m A B n, T a A ∧ T b B ∧ am_mul Q e o b f m ∧ IntrinsicSum Q a m x ∧
    am_mul R E O B F n ∧ IntrinsicSum R A n y

/-- Compute the two Hermitian pairings from the related coordinates.
    Every intermediate scalar is supplied by the first plane and carried
    across the same relation, including both adjoints. -/
theorem cc_plane_edge (w : rw_marked Q e o f M D P) (w' : rw_marked R E O F M' D' P')
    (ee : Q e e) (EE : R E E) (h : cc_scalar Q e o R E O T)
    (hx : cc_vector Q e o f R E O F T x u) (hy : cc_vector Q e o f R E O F T y v) :
    Q x y ↔ R u v := by
  obtain ⟨axis,left,_,one,_,row,add,mul,star⟩ := h
  obtain ⟨a,b,m,A,B,n,ta,tb,bf,am,BF,AN⟩ := hx
  obtain ⟨c,d,p,C,D₁,q,tc,td,df,cp,DF,CQ⟩ := hy
  obtain ⟨i,ri,ci,_⟩ := am_star_total w (axis _ _ tc).1
  obtain ⟨j,rj,dj,_⟩ := am_star_total w (axis _ _ td).1
  obtain ⟨l,ai,_⟩ := am_total w (axis _ _ ta).1 i
  obtain ⟨r,bj,_⟩ := am_total w (axis _ _ tb).1 j
  obtain ⟨s,lr⟩ := (an_group w).reversible.toProbeSum.total l r
  have xy := ap_formula w am bf cp df ci dj ai bj lr
  obtain ⟨_,ti⟩ := left i ri
  obtain ⟨_,tj⟩ := left j rj
  obtain ⟨_,tl⟩ := left l (am_closed w ai ri)
  obtain ⟨_,tr⟩ := left r (am_closed w bj rj)
  obtain ⟨_,ts⟩ := left s xy.1
  have uv := ap_formula w' AN BF CQ DF ((star tc ti).mp ci) ((star td tj).mp dj)
    ((mul ta ti tl).mp ai) ((mul tb tj tr).mp bj) ((add tl tr ts).mp lr)
  exact (cc_pair_is_one ee xy).trans ((row ts one).trans (cc_pair_is_one EE uv).symm)

/-- Extend the scalar correspondence to a contact correspondence at the
    prescribed marks. No representative of a row is chosen globally. -/
theorem cc_plane (w : rw_marked Q e o f M D P) (v : rw_marked R E O F M' D' P')
    (ee : Q e e) (EE : R E E) (h : cc_scalar Q e o R E O T) :
    ∃ H, Bridge Q R H ∧ H e E := by
  refine ⟨cc_vector Q e o f R E O F T,⟨?_,?_,fun hx hy => cc_plane_edge w v ee EE h hx hy⟩,?_⟩
  · intro x
    obtain ⟨a,b,m,ra,rb,bf,am⟩ := av_coordinates w x
    obtain ⟨A,ta⟩ := h.2.1 a ra
    obtain ⟨B,tb⟩ := h.2.1 b rb
    obtain ⟨n,BF,_⟩ := am_total v (h.1 b B tb).2 F
    obtain ⟨y,AN⟩ := (an_group v).reversible.toProbeSum.total A n
    exact ⟨y,a,b,m,A,B,n,ta,tb,bf,am,BF,AN⟩
  · intro y
    obtain ⟨A,B,n,rA,rB,BF,AN⟩ := av_coordinates v y
    obtain ⟨a,ta⟩ := h.2.2.1 A rA
    obtain ⟨b,tb⟩ := h.2.2.1 B rB
    obtain ⟨m,bf,_⟩ := am_total w (h.1 b B tb).1 f
    obtain ⟨x,am⟩ := (an_group w).reversible.toProbeSum.total a m
    exact ⟨x,a,b,m,A,B,n,ta,tb,bf,am,BF,AN⟩
  exact ⟨e,o,o,E,O,O,h.2.2.2.1,h.2.2.2.2.1,am_zero_left,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2,am_zero_left,
    ((an_group v).reversible.toProbeSum.zero (ra_origin v) E).2⟩

#print axioms cc_pair_is_one
#print axioms cc_vector
#print axioms cc_plane_edge
#print axioms cc_plane
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
