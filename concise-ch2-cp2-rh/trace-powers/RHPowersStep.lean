import RHRadiusReturn
import RHIntervalRoots
import RHAutomorphyWeight
import RHRepeatUnordered
import RHSixAction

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

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- Split the local polynomial by sum α+β=n+z+1 and product αβ=n.
    With a=α−1 the identity aβ+z=a works even at a double root. -/
theorem powers_factor (w : rw_marked Q e o f M D P)
    (nz : IntrinsicSum Q n z j) (je : IntrinsicSum Q j e t)
    (sum : IntrinsicSum Q α β t) (prod : am_mul Q e o α β n) :
    ∃ a r, IntrinsicSum Q e a α ∧ am_mul Q e o a β r ∧ IntrinsicSum Q r z a := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨a,ea⟩ := group.reversible.onto e α
  obtain ⟨r,ar,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w prod) ea) β
  have br := ad_right w group ea am_one_left ar prod
  obtain ⟨v,rz⟩ := total r z
  have bv := az_rotate w br rz nz
  obtain ⟨m,ab⟩ := total a β
  have mj := group.cancel (az_rotate w ea ab sum) (an_swap w je) am_refl
  have av := group.cancel (an_swap w ab) bv mj
  exact ⟨a,r,ea,ar,(ag_rows w am_refl am_refl (am_rev av)).mp rz⟩

/-- The coordinate y=h+a u advances by α and x=β u+y. -/
theorem powers_update (w : rw_marked Q e o f M D P)
    (ea : IntrinsicSum Q e a α) (prod : am_mul Q e o α β n)
    (ar : am_mul Q e o a β r) (rz : IntrinsicSum Q r z a)
    (step : NormStep Q e o z n u h x j) (old : RadiusFlux Q e o a u h y)
    (bu : am_mul Q e o β u b) (ay : am_mul Q e o α y Y) :
    IntrinsicSum Q b y x ∧ RadiusFlux Q e o a x j Y := by
  have group := an_group w
  obtain ⟨l,k,zu,hj,nu,kj⟩ := step
  obtain ⟨d,au,hd⟩ := old
  obtain ⟨m,ab,_⟩ := am_total w (ad_axis w ar) b
  have ml := ad_right w group rz (am_compose w ar bu ab) zu au
  obtain ⟨_,αb,_⟩ := am_total w (ad_axis w prod) b
  have bm := ad_right w group ea am_one_left ab
    (am_move w αb am_refl am_refl (am_rev (am_assoc w prod bu nu αb)))
  have jm := defect_assoc w hj (an_swap w ml) hd
  have byx := az_rotate w bm (an_swap w jm) kj
  obtain ⟨q,yq,_⟩ := am_total w (ad_axis w ar) y
  obtain ⟨s,ax,_⟩ := am_total w (ad_axis w ar) x
  have ms := ag_distrib w byx ab yq ax
  have yY := ad_right w group ea am_one_left yq ay
  exact ⟨byx,s,ax,az_rotate w jm ms yY⟩

theorem powers_kernel (w : rw_marked Q e o f M D P)
    (ea : IntrinsicSum Q e a α) (prod : am_mul Q e o α β n)
    (ar : am_mul Q e o a β r) (rz : IntrinsicSum Q r z a)
    (rb : Aligned Q e β) (step : NormStep Q e o z n u h x j) (old : RadiusFlux Q e o a u h o) :
    am_mul Q e o β u x ∧ RadiusFlux Q e o a x j o := by
  obtain ⟨_,βu,_⟩ := am_total w rb u
  obtain ⟨bx,flux⟩ := powers_update w ea prod ar rz step old βu (am_zero_right w (ad_axis w prod))
  exact ⟨am_move w βu am_refl am_refl ((rc_add_zero w am_refl).mp bx),flux⟩

#print axioms powers_factor
#print axioms powers_update
#print axioms powers_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
