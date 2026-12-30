import RHDefectDensity
import RHRicciColumns
import RHRadial
import RHSignedMinor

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

/-- Rotate an existing marker onto the scalar axis without changing its
    minimum, energy or radius. The same f now works at every marker. -/
theorem axis_marker (w : rw_marked Q e o f M D P)
    (mark : EnergyMarker Q e o h x t H) :
    ∃ y, EnergyMarker Q e o h y t H ∧ Aligned Q e y ∧ ap_value Q e o f y o := by
  obtain ⟨bx,scale,r,xx,rt,hr⟩ := mark
  obtain ⟨y,fixed,sq⟩ := ro_diag w xx
  have yy := norm_pair_axis w (p:=y) (n:=r) ⟨y,fixed,sq⟩
  obtain ⟨m,xm⟩ := hs_total w false am_unit am_unit x x
  have mr := (shell_equations (p:=o) w xx).2.mp xm
  have ym := (shell_equations (p:=o) w yy).2.mpr mr
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have yf := (ap_coordinates w (zero y).2 am_zero_left (ad_axis w sq)).2
  exact ⟨y,⟨(hs_ball w ym).mpr ((hs_ball w xm).mp bx),scale,r,yy,rt,hr⟩,
    ad_axis w sq,ap_swap w yf am_star_zero⟩

/-- For the original unit f perpendicular to x, the metric reads 1/D. -/
theorem transverse_metric (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (nd : ¬ SameRow Q d o)
    (fx : ap_value Q e o f x o) :
    ∃ a, TangentPair Q e o sign x x f f a ∧ am_mul Q e o d a e := by
  obtain ⟨a,ra,_,_,da,_⟩ := am_inverse w (hs_axis w base) nd
  obtain ⟨p,af,_⟩ := am_total w ra f
  obtain ⟨_,dp,_⟩ := am_total w (hs_axis w base) p
  have df := am_move w dp am_refl am_refl (am_rev (am_assoc w da af am_one_left dp))
  have px := ap_linear w fx af (am_zero_right w ra)
  obtain ⟨i,si⟩ := hs_sign_total w sign o
  have ix : am_mul Q e o i x o :=
    am_move w am_zero_left (am_rev ((hs_sign_zero w si).mpr am_refl)) am_refl am_refl
  have tilt : Tilt Q e o sign x x p p :=
    ⟨i,o,⟨o,px,si⟩,ix,((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2⟩
  have first : FirstResponse Q e o sign x x f p :=
    (response_iff w).mpr ⟨fun h => nd (hs_unique w base h),d,p,base,tilt,df⟩
  exact ⟨a,⟨p,first,ap_linear w (trace_basis w) af (am_one_right w ra)⟩,da⟩

/-- The Ricci trace at f exists and is characterized by D T = ±3. -/
theorem transverse_ricci (w : rw_marked Q e o f M D P)
    (base : hs_pair Q e o sign e x e x d) (nd : ¬ SameRow Q d o)
    (fx : ap_value Q e o f x o) (two : IntrinsicSum Q e e a)
    (three : IntrinsicSum Q a e b) (sk : hs_sign Q o sign b k) :
    (∃ s, RicciTensor Q e o f sign x x f f s) ∧
    ∀ s, RicciTensor Q e o f sign x x f f s ↔ am_mul Q e o d s k := by
  obtain ⟨i,ti,di⟩ := transverse_metric w base nd fx
  have rb := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨j,bj,_⟩ := am_total w rb i
  obtain ⟨z,sz⟩ := hs_sign_total w sign j
  refine ⟨⟨z,(ricci_factor w two three ti bj).mpr sz⟩,?_⟩
  intro s
  obtain ⟨c,dc,_⟩ := am_total w (hs_axis w base) j
  have db := am_move w dc am_refl am_refl (az_actions w (ap_star_add w) bj dc di (am_one_right w rb))
  constructor
  · intro read
    obtain ⟨_,ds,_⟩ := am_total w (hs_axis w base) s
    have bs := hs_sign_scale w ((ricci_factor w two three ti bj).mp read) db ds
    exact am_move w ds am_refl am_refl (hs_sign_unique w bs sk am_refl)
  intro ds
  obtain ⟨_,dz,_⟩ := am_total w (hs_axis w base) z
  have dz' := am_move w dz am_refl am_refl (hs_sign_unique w (hs_sign_scale w sz db dz) sk am_refl)
  have eq := (am_cancel w nd dz' ds).mpr am_refl
  exact (ricci_factor w two three ti bj).mpr
    (hs_sign_scale w sz am_one_left (am_move w am_one_left am_refl am_refl eq))

/-- If t + g = s then D(y) + (±g) = D(x) with the same sign. -/
theorem marker_shift (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J)
    (dx : hs_pair Q e o sign e x e x E) (dy : hs_pair Q e o sign e y e y F)
    (tg : IntrinsicSum Q t g s) (gz : hs_sign Q o sign g z) : IntrinsicSum Q F z E := by
  obtain ⟨_,_,r,xx,rt,_⟩ := first
  obtain ⟨_,_,p,yy,ps,_⟩ := second
  have group := an_group w
  obtain ⟨_,pg⟩ := group.reversible.toProbeSum.total p g
  have cr := group.cancel (an_swap w (defect_assoc w pg (an_swap w tg) ps)) (an_swap w rt) am_refl
  obtain ⟨_,i,xu,ui,ei⟩ := (hs_affine w).mp dx
  obtain ⟨_,j,yv,vj,ej⟩ := (hs_affine w).mp dy
  have vg := (ag_rows w (ap_unique w yy yv) am_refl (am_trans cr (ap_unique w xx xu))).mp pg
  exact defect_assoc w ej ((trace_sign_sum w vj gz vg).mpr ui) ei

/-- Clear the two positive denominators. The two signs cancel, so the
    difference of the traces has the order of the difference of minima. -/
theorem transverse_gap (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J)
    (dx : hs_pair Q e o sign e x e x E) (dy : hs_pair Q e o sign e y e y F)
    (sk : hs_sign Q o sign b k) (ea : am_mul Q e o E A k) (fb : am_mul Q e o F B k)
    (ef : am_mul Q e o E F W) (tg : IntrinsicSum Q t g s) (au : IntrinsicSum Q A u B)
    (bg : am_mul Q e o b g v) : am_mul Q e o W u v := by
  obtain ⟨z,gz⟩ := hs_sign_total w sign g
  have fz := marker_shift w first second dx dy tg gz
  have rb := ad_axis w bg
  have rk := hs_sign_axis w rb sk
  have rg := az_diff_axis w first.2.1.1 second.2.1.1 tg
  have kz := signed_product_cancel w rb rg bg sk gz
  obtain ⟨_,fk,_⟩ := am_total w (hs_axis w dy) k
  obtain ⟨_,ek,_⟩ := am_total w (hs_axis w dx) k
  have diff := ag_distrib w fz (aq_comm w fk rk) kz (aq_comm w ek rk)
  have wa := am_compose w (aq_comm w ef (hs_axis w dy)) ea fk
  have wb := am_compose w ef fb ek
  obtain ⟨_,wu,_⟩ := am_total w (am_closed w ef (hs_axis w dy)) u
  exact am_move w wu am_refl am_refl ((an_group w).cancel (ag_distrib w au wa wu wb) diff am_refl)

theorem marker_denominator (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (dx : hs_pair Q e o sign e x e x E) :
    ro_positive Q e o E := by
  cases sign
  · exact (hs_ball w dx).mp first.1
  exact compact_positive w dx

theorem marker_reading (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (fx : ap_value Q e o f x o)
    (sign : Bool) : ∃ A, RicciTensor Q e o f sign x x f f A := by
  obtain ⟨E,dx⟩ := hs_total w sign am_unit am_unit x x
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := total e e
  obtain ⟨b,three⟩ := total a e
  obtain ⟨k,sk⟩ := hs_sign_total w sign b
  exact (transverse_ricci w dx (marker_denominator w first dx).2 fx two three sk).1

/-- The weak comparison and its equality case for the original transverse
    unit. Both directions hold for arbitrary splits without ordering them. -/
theorem transverse_order (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J)
    (fx : ap_value Q e o f x o) (fy : ap_value Q e o f y o)
    (ra : RicciTensor Q e o f sign x x f f A) (rb : RicciTensor Q e o f sign y y f f B) :
    (SameRow Q A B ↔ H = J) ∧
    ((∃ u, IntrinsicSum Q A u B ∧ ro_real_square Q e o u) ↔
     ∃ v, IntrinsicSum Q H v J ∧ ro_real_square Q e o v) := by
  have group := an_group w
  obtain ⟨a,two⟩ := group.reversible.toProbeSum.total e e
  obtain ⟨b,three⟩ := group.reversible.toProbeSum.total a e
  obtain ⟨k,sk⟩ := hs_sign_total w sign b
  have pb := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  obtain ⟨E,dx⟩ := hs_total w sign am_unit am_unit x x
  obtain ⟨F,dy⟩ := hs_total w sign am_unit am_unit y y
  have pe := marker_denominator w first dx
  have pf := marker_denominator w second dy
  have ea := ((transverse_ricci w dx pe.2 fx two three sk).2 A).mp ra
  have fb := ((transverse_ricci w dy pf.2 fy two three sk).2 B).mp rb
  obtain ⟨W,ef,_⟩ := am_total w (hs_axis w dx) F
  obtain ⟨g,tg⟩ := group.reversible.onto t s
  obtain ⟨u,au⟩ := group.reversible.onto A B
  obtain ⟨_,bg,_⟩ := am_total w (am_star_axis w (ro_self w pb.1)) g
  have wu := transverse_gap w first second dx dy sk ea fb ef tg au bg
  have pw := ro_product w pe.1 pf.1 ef
  have nw := aq_live w ef pe.2 pf.2
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have ab : SameRow Q A B ↔ SameRow Q u o :=
    ⟨fun r => group.cancel au (zero A).2 (am_rev r),
      fun z => group.single (zero A).2 ((ag_rows w am_refl z am_refl).mp au)⟩
  have ug : SameRow Q u o ↔ SameRow Q g o :=
    ⟨fun z => ((am_zero w bg).mp ((am_zero w wu).mpr (.inr z))).resolve_left pb.2,
     fun z => ((am_zero w wu).mp ((am_zero w bg).mpr (.inr z))).resolve_left nw⟩
  have gs : SameRow Q g o ↔ t = s :=
    ⟨fun z => pin (rw_exact pin second.2.1.1)
      (group.single (zero t).2 ((ag_rows w am_refl z am_refl).mp tg)),
      fun eq => by
        subst s
        exact group.cancel tg (zero t).2 am_refl⟩
  have energy := (marker_orbit (K:=ac_compact Q e o) (L:=ac_partner Q e o) w pin
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) first second).1
  refine ⟨ab.trans (ug.trans (gs.trans energy.symm)), Iff.trans ?_
    (defect_order w first.2.1 second.2.1).2.symm⟩
  constructor
  · rintro ⟨_,add,sq⟩
    have uv := ro_product w pw (ro_transport w sq (group.cancel add au am_refl)) wu
    exact ⟨g,tg,ro_quot w pb.1 uv pb.2 (aq_comm w bg (az_diff_axis w first.2.1.1 second.2.1.1 tg))⟩
  rintro ⟨_,add,sq⟩
  have gv := ro_product w pb.1 (ro_transport w sq (group.cancel add tg am_refl)) bg
  have rk := hs_sign_axis w (am_star_axis w (ro_self w pb.1)) sk
  have ru := az_diff_axis w (divide_axis w pe ea rk) (divide_axis w pf fb rk) au
  exact ⟨u,au,ro_quot w pw gv nw (aq_comm w wu ru)⟩

/-- Both signs use the same markers and the same f. The field operations,
    two prime splits and the trace comparisons share the same frame. -/
def TransverseLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  MarkerLaws Q e o i K L ∧
  (∀ h x t H, EnergyMarker Q e o h x t H →
    ∃ y, EnergyMarker Q e o h y t H ∧ Aligned Q e y ∧ ap_value Q e o f y o ∧
      ∀ sign, ∃ A, RicciTensor Q e o f sign y y f f A) ∧
  ∀ h x y t s H J, EnergyMarker Q e o h x t H → EnergyMarker Q e o h y s J →
    ap_value Q e o f x o → ap_value Q e o f y o →
    ∀ sign A B, RicciTensor Q e o f sign x x f f A → RicciTensor Q e o f sign y y f f B →
      (SameRow Q A B ↔ H = J) ∧
      (SameRow Q A B ↔ DensityMatch Q e o f sign x y y) ∧
      ((∃ u, IntrinsicSum Q A u B ∧ ro_real_square Q e o u) ↔
        ∃ v, IntrinsicSum Q H v J ∧ ro_real_square Q e o v)

theorem transverse_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : TransverseLaws Q e o f i K L := by
  refine ⟨marker_laws w pin k' l' hi,?_,?_⟩
  · intro h x t H first
    obtain ⟨y,mark,ry,fy⟩ := axis_marker w first
    exact ⟨y,mark,ry,fy,marker_reading w mark fy⟩
  intro h x y t s H J first second fx fy sign A B ra rb
  obtain ⟨eq,le⟩ := transverse_order w pin first second fx fy ra rb
  exact ⟨eq,eq.trans (marker_density w pin k' l' first second sign).1.symm,le⟩

theorem transverse_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ TransverseLaws Q e o f i K L ∧
      hs_member K L (TransverseLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := transverse_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem transverse_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ TransverseLaws Q e o f i K L ∧
      hs_member K L (TransverseLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,transverse_from_datum h⟩

#print axioms axis_marker
#print axioms transverse_metric
#print axioms transverse_ricci
#print axioms marker_shift
#print axioms transverse_gap
#print axioms marker_denominator
#print axioms marker_reading
#print axioms transverse_order
#print axioms TransverseLaws
#print axioms transverse_laws
#print axioms transverse_from_datum
#print axioms transverse_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
