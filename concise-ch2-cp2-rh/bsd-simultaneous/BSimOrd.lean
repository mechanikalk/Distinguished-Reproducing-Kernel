import BAmReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n A B x y : X}

/-- An abscissa pole forces the ordinate to have a pole at the
    same prime. If d clears y² away from n, the product d(b³y²)
    would be both divisible and indivisible by n. -/
theorem bsim_pole (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (pole : BPoAt Q e o n n x) :
    ¬ BPoClear Q e o n y := by
  intro cy
  obtain ⟨u,c,a,nx,hc,cu,ha,oa⟩ := pole
  obtain ⟨b,cn,_⟩ := am_total w (ad_axis w cu) n
  have hb := whole_mul w hc (.inl prime.1) cn
  have eb : BPEven Q e o n b := ⟨c,hc,aq_comm w cn (cd_axis w prime.1)⟩
  obtain ⟨L,C,Y,H,bb,bL,yy,CY,hH,oh,_⟩ :=
    bpo_tangent_scale w prime hA hB pt hb eb (am_compose w cn nx cu) ha oa
  have ec := bp_even_times w eb (whole_mul w hb hb bb) bL
  obtain ⟨d,v,hd,od,dY,hv⟩ := bpo_mul w prime cy cy yy
  obtain ⟨t,dH,_⟩ := am_total w (ad_axis w dY) H
  exact bp_odd_product w prime hd hH od oh dH
    (bp_even_times w ec hv (packet_commute w dY CY dH))

/-- Any clearing of the ordinate away from n guarantees one
    for the abscissa on the same equation. -/
theorem bsim_regular (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (cy : BPoClear Q e o n y) :
    BPoClear Q e o n x :=
  (bpo_either w prime pt.1).resolve_left (fun pole => bsim_pole w prime hA hB pt pole cy)

#print axioms bsim_pole
#print axioms bsim_regular
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
