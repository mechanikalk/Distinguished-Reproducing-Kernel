import RHRadiusBound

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
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- A real scalar whose square is less than j² is less than j for j>0. -/
theorem radius_less (w : rw_marked Q e o f M D P) (pj : ro_positive Q e o j)
    (sq : am_star Q e o q q) (qq : am_mul Q e o q q u) (jj : am_mul Q e o j j v)
    (lt : ro_less Q e o u v) : ro_less Q e o q j := by
  have group := an_group w
  obtain ⟨t,jt⟩ := group.reversible.onto j q
  have st := ro_difference w (ro_self w pj.1) sq jt
  suffices nt : ¬ ro_real_square Q e o t by
    rcases ro_trichotomy w st with h|pt|⟨y,py,ty⟩
    · exact False.elim (nt (ro_transport w ro_zero (am_rev h)))
    · exact False.elim (nt pt.1)
    exact ⟨y,py,ro_back w jt ty⟩
  intro pt
  have pq := ro_add w pj.1 pt jt
  obtain ⟨l,jq,_⟩ := am_total w (ad_axis w jj) q
  obtain ⟨x,tq,_⟩ := am_total w (am_star_axis w st) q
  have lx := ad_right w group jt jq tq qq
  exact gap_exclude w pj.1 pt jt jj jq (ro_product w pt pq tq) lx lt

/-- Choose a positive tolerance for a product even when n vanishes. -/
theorem radius_product (w : rw_marked Q e o f M D P) (pn : ro_real_square Q e o n)
    (pb : ro_positive Q e o b) :
    ∃ y, ro_positive Q e o y ∧ ∀ m h, ro_real_square Q e o m → am_mul Q e o n m h →
      ro_less Q e o m y → ro_less Q e o h b := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,ne⟩ := total n e
  have pk := ro_rise w pn (ro_unit w) ne
  have rk := am_star_axis w (ro_self w pk.1)
  obtain ⟨y,yk⟩ := ap_divide w rk (am_star_axis w (ro_self w pb.1)) pk.2
  have py : ro_positive Q e o y := ⟨ro_quot w pk.1 pb.1 pk.2 yk,
    fun h => pb.2 ((am_zero w yk).mpr (.inl h))⟩
  refine ⟨y,py,?_⟩
  intro m h pm nm lt
  obtain ⟨t,km,_⟩ := am_total w rk m
  exact shell_below w (ad_right w (an_group w) ne nm am_one_left km) pm
    ((ro_dilate w pk km (aq_comm w yk rk)).mp lt)

/-- For fixed d, N(d+x)=N(d)+N(x)+q, where q=d x*+x d*.
    The comparison of q with j uses only norms on the recovered axis. -/
theorem radius_mixed (w : rw_marked Q e o f M D P)
    (dn : NormAt Q e o d n) (pj : ro_positive Q e o j) :
    ∃ y, ro_positive Q e o y ∧ ∀ x u m v, IntrinsicSum Q d x u →
      NormAt Q e o x m → NormAt Q e o u v → ro_less Q e o m y →
        ∃ q a, IntrinsicSum Q n m a ∧ IntrinsicSum Q a q v ∧ ro_less Q e o q j := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,jj,_⟩ := am_total w (am_star_axis w (ro_self w pj.1)) j
  have pJ : ro_positive Q e o J := ⟨ro_product w pj.1 pj.1 jj,aq_live w jj pj.2 pj.2⟩
  obtain ⟨b,pb,_,small⟩ := gap_radius w pJ
  obtain ⟨y,py,prod⟩ := radius_product w (ro_diag w (norm_pair_axis w dn)) pb
  refine ⟨y,py,?_⟩
  intro x u m v dx xm uv lt
  have dd := norm_pair_axis w dn
  have xx := norm_pair_axis w xm
  obtain ⟨p,px,_⟩ := ap_total w d x
  obtain ⟨r,rd,_⟩ := ap_total w x d
  obtain ⟨q,pr⟩ := total p r
  obtain ⟨a,nm⟩ := total n m
  obtain ⟨h,nh,_⟩ := am_total w (norm_aligned w dn) m
  have ph := axis_product w dn xm px rd nh
  have sp := aq_star w px rd
  have rh := aq_comm w ph rd.1
  have sq := ap_star_add w sp (am_star_rev w sp) pr (an_swap w pr)
  obtain ⟨l,qq,_⟩ := am_total w (am_star_axis w sq) q
  have low := prod m h (ro_diag w xx) nh lt
  have qj := radius_less w pj sq qq jj
    (small p r q h h l pr ⟨r,sp,ph⟩ ⟨p,am_star_rev w sp,rh⟩ ⟨q,sq,qq⟩ low low)
  obtain ⟨k,np⟩ := total n p
  obtain ⟨g,mr⟩ := total m r
  obtain ⟨_,kg⟩ := total k g
  have val := ap_add w (ah_add_right w dd px dx np) (ah_add_right w rd xx dx (an_swap w mr)) dx kg
  exact ⟨q,a,nm,(ag_rows w am_refl am_refl (ap_unique w val (norm_pair_axis w uv))).mp
    (raq_medial w np mr nm pr kg),qj⟩

#print axioms radius_less
#print axioms radius_product
#print axioms radius_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
