import RHAutomorphyReturn
import RHMarkerTrace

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {H J : X}

/-- Compare arbitrary motions x ↦ y of the two signs. With positive
    scale P, negative-face scale M and target diagonals c,d, the
    equation is (M-P)cd = 2(t-s), where t,s are the two minima. -/
theorem factor_difference (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J)
    (px : hs_pair Q e o true e x e x a) (mx : hs_pair Q e o false e x e x b)
    (py : hs_pair Q e o true e y e y c) (my : hs_pair Q e o false e y e y d)
    (pc : am_mul Q e o p c a) (md : am_mul Q e o m d b)
    (sg : IntrinsicSum Q s g t) (pl : IntrinsicSum Q p l m)
    (cd : am_mul Q e o c d r) (two : IntrinsicSum Q e e k)
    (gk : am_mul Q e o g k n) : am_mul Q e o l r n := by
  have ac := marker_shift w second first py px sg (show hs_sign Q o true g g from am_refl)
  obtain ⟨z,gz⟩ := hs_sign_total w false g
  have db := ro_back w (marker_shift w second first my mx sg gz) (an_swap w gz)
  have rc := hs_axis w py
  have rd := hs_axis w my
  have pr := ad_axis w pc
  have mr := ad_axis w md
  have rg := ad_axis w gk
  obtain ⟨u,pu,_⟩ := am_total w pr r
  obtain ⟨v,mv,_⟩ := am_total w mr r
  have ad := am_compose w pc cd pu
  have bc := am_compose w md (aq_comm w cd rd) mv
  obtain ⟨_,gc,_⟩ := am_total w rg c
  obtain ⟨_,gd,_⟩ := am_total w rg d
  have sum := signed_diagonal_sum w py my two
  have cross := az_rotate w (ad_right w (an_group w) ac ad gd cd)
    (ag_distrib w (an_swap w sum) gd gc gk)
    (ad_right w (an_group w) db (aq_comm w cd rd) gc bc)
  obtain ⟨_,lr,_⟩ := am_total w (az_diff_axis w pr mr pl) r
  exact am_move w lr am_refl am_refl
    ((an_group w).cancel (ad_right w (an_group w) pl pu lr mv) cross am_refl)

/-- Compare the magnitudes in the direction needed at the two primes.
    Neither the sign of their difference nor any agreement is required. -/
theorem factor_order (w : rw_marked Q e o f M D P)
    (first : EnergyMarker Q e o h x t H) (second : EnergyMarker Q e o h y s J)
    (plus : hs_preserves Q e o true R) (minus : hs_preserves Q e o false S)
    (one : ChartLift Q e o R x y i) (two : ChartLift Q e o S x y j)
    (ni : NormAt Q e o i p) (nj : NormAt Q e o j m) :
    ((∃ l, IntrinsicSum Q p l m ∧ ro_real_square Q e o l) ↔
      ∃ a, IntrinsicSum Q J a H ∧ ro_real_square Q e o a) ∧
    (SameRow Q p m ↔ SameRow Q t s) := by
  have group := an_group w
  obtain ⟨a,px⟩ := hs_total w true am_unit am_unit x x
  obtain ⟨b,mx⟩ := hs_total w false am_unit am_unit x x
  obtain ⟨c,py⟩ := hs_total w true am_unit am_unit y y
  obtain ⟨d,my⟩ := hs_total w false am_unit am_unit y y
  have pc := lift_diagonal w plus one px py ni
  have md := lift_diagonal w minus two mx my nj
  obtain ⟨r,cd,_⟩ := am_total w (hs_axis w py) d
  have pr := ro_times w (compact_positive w py) ((hs_ball w my).mp second.1) cd
  obtain ⟨k,ee⟩ := group.reversible.toProbeSum.total e e
  have pk := ro_rise w (ro_unit w).1 (ro_unit w) ee
  obtain ⟨g,sg⟩ := group.reversible.onto s t
  obtain ⟨l,pl⟩ := group.reversible.onto p m
  obtain ⟨n,gk,_⟩ := am_total w (az_diff_axis w second.2.1.1 first.2.1.1 sg) k
  have lr := factor_difference w first second px mx py my pc md sg pl cd ee gk
  refine ⟨Iff.trans ?_ (defect_order w second.2.1 first.2.1).2.symm,?_⟩
  · constructor
    · rintro ⟨_,q,sq⟩
      have pn := ro_product w (ro_transport w sq (group.cancel q pl am_refl)) pr.1 lr
      exact ⟨g,sg,ro_quot w pk.1 pn pk.2 gk⟩
    rintro ⟨_,q,sq⟩
    have pn := ro_product w (ro_transport w sq (group.cancel q sg am_refl)) pk.1 gk
    exact ⟨l,pl,ro_quot w pr.1 pn pr.2 lr⟩
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  constructor
  · intro pm
    have l0 := group.cancel pl (zero p).2 (am_rev pm)
    have g0 := ((am_zero w gk).mp ((am_zero w lr).mpr (.inl l0))).resolve_right pk.2
    exact am_rev ((rc_add_zero w g0).mp sg)
  intro ts
  have g0 := group.cancel sg (zero s).2 ts
  have l0 := ((am_zero w lr).mp ((am_zero w gk).mpr (.inl g0))).resolve_right pr.2
  exact (rc_add_zero w l0).mp pl

#print axioms factor_difference
#print axioms factor_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
