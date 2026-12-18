import RHChartReturn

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- The trace reads the two diagonal components in the recovered unit frame. -/
def PlaneTrace (Q : X → X → Prop) (e o f : X) (T : X → X → Prop) (s : X) :=
  ∃ i j a b, T e i ∧ T f j ∧ ap_value Q e o i e a ∧ ap_value Q e o j f b ∧
    IntrinsicSum Q a b s

/-- For the signed evaluation φ against y, the operator sends
    v to φ(u)v + φ(v)u. -/
def RankShift (Q : X → X → Prop) (e o : X) (sign : Bool) (y u v z : X) :=
  ∃ a b, SignedProbe Q e o sign y u a ∧ SignedProbe Q e o sign y v b ∧
    FrameSum Q e o v u a b z

theorem trace_rank_total (w : rw_marked Q e o f M D P) (sign : Bool) (y u v : X) :
    ∃ z, RankShift Q e o sign y u v z := by
  obtain ⟨a,ha⟩ := signed_total w sign y u
  obtain ⟨b,hb⟩ := signed_total w sign y v
  obtain ⟨z,hz⟩ := frame_sum_total w (signed_axis w ha) (signed_axis w hb) v u
  exact ⟨z,a,b,ha,hb,hz⟩

theorem trace_basis (w : rw_marked Q e o f M D P) : ap_value Q e o f f e := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (ap_coordinates w (zero f).1 am_one_left (am_null w)).2

/-- The two diagonal corrections add to φ(u) by expansion of u in e,f. -/
theorem trace_columns (w : rw_marked Q e o f M D P) (h : SignedProbe Q e o sign y u a)
    (first : RankShift Q e o sign y u e x) (second : RankShift Q e o sign y u f z) :
    ∃ i j, ap_value Q e o x e i ∧ ap_value Q e o z f j ∧
      ∀ d s, IntrinsicSum Q a a d → (IntrinsicSum Q i j s ↔ IntrinsicSum Q d a s) := by
  obtain ⟨_,b,hu,hb,_,_,ae,bu,ex⟩ := first
  obtain ⟨_,c,gu,hc,_,_,af,cu,fz⟩ := second
  obtain ⟨p,q,k,rp,rq,qf,pk⟩ := av_coordinates w u
  obtain ⟨ue,uf⟩ := ap_coordinates w pk qf rp
  obtain ⟨l,bp,_⟩ := am_total w (ad_axis w bu) p
  obtain ⟨m,cq,_⟩ := am_total w (ad_axis w cu) q
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,lm⟩ := add l m
  have read := signed_sum w
    (signed_scale w hb (am_one_right w rp) (aq_comm w bp rp))
    (signed_scale w hc qf (aq_comm w cq rq)) pk lm
  have total := (ag_rows w am_refl am_refl (signed_unique w read h)).mp lm
  have ea := am_move w ae (signed_unique w hu h) am_refl am_refl
  have fa := am_move w af (signed_unique w gu h) am_refl am_refl
  have unit := am_one_right w (signed_axis w h)
  obtain ⟨i,al⟩ := add a l
  obtain ⟨j,am⟩ := add a m
  refine ⟨i,j,ap_add w (ap_linear w (ap_scalar w am_unit) ea unit) (ap_linear w ue bu bp) ex al,
    ap_add w (ap_linear w (trace_basis w) fa unit) (ap_linear w uf cu cq) fz am,?_⟩
  intro d s aa
  obtain ⟨r,dl⟩ := add d l
  have ia := an_swap w (az_rotate w aa al dl)
  exact ⟨fun ij => az_rotate w dl total (defect_assoc w ia am ij),
    fun da => az_rotate w ia am (defect_assoc w dl total da)⟩

theorem trace_rank (w : rw_marked Q e o f M D P) (h : SignedProbe Q e o sign y u a) :
    PlaneTrace Q e o f (RankShift Q e o sign y u) s ↔
    ∃ d, IntrinsicSum Q a a d ∧ IntrinsicSum Q d a s := by
  constructor
  · rintro ⟨x,z,_,_,first,second,xe,zf,ij⟩
    obtain ⟨_,_,xi,zj,law⟩ := trace_columns w h first second
    obtain ⟨d,aa⟩ := (an_group w).reversible.toProbeSum.total a a
    exact ⟨d,aa,(law d s aa).mp
      ((ag_rows w (ap_unique w xe xi) (ap_unique w zf zj) am_refl).mp ij)⟩
  rintro ⟨d,aa,da⟩
  obtain ⟨x,first⟩ := trace_rank_total w sign y u e
  obtain ⟨z,second⟩ := trace_rank_total w sign y u f
  obtain ⟨i,j,xi,zj,law⟩ := trace_columns w h first second
  exact ⟨x,z,i,j,first,second,xi,zj,(law d s aa).mpr da⟩

theorem trace_scalar (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    PlaneTrace Q e o f (am_mul Q e o a) s ↔ IntrinsicSum Q a a s := by
  have unit := am_one_right w ra
  constructor
  · rintro ⟨x,z,_,_,ae,af,xe,zf,ij⟩
    have xa := ap_linear w (ap_scalar w am_unit) ae unit
    have za := ap_linear w (trace_basis w) af unit
    exact (ag_rows w (ap_unique w xe xa) (ap_unique w zf za) am_refl).mp ij
  intro aa
  obtain ⟨z,af,_⟩ := am_total w ra f
  exact ⟨a,z,a,a,unit,af,ap_scalar w ra,ap_linear w (trace_basis w) af unit,aa⟩

#print axioms PlaneTrace
#print axioms RankShift
#print axioms trace_rank_total
#print axioms trace_basis
#print axioms trace_columns
#print axioms trace_rank
#print axioms trace_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
