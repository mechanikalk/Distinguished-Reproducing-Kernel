import ThermalPairWindow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The matched radius satisfies m + t = 1 and t s = m.
    All its points are available as partner inputs. -/
theorem thermal_pair_sphere (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ux : U' x) (xx : ap_value Q e o x x s) :
    ∃ u m t, ap_value Q e o u u m ∧ IntrinsicSum Q m t e ∧
      ro_positive Q e o t ∧ am_mul Q e o t s m ∧
      ∀ v, ap_value Q e o v v m → MatchedRows Q e o K L U' v := by
  obtain ⟨d,xd,_⟩ := (compact_entries w kc).2.2 x
  obtain ⟨r,h,_,m,t,a,_,u,xr,er,_,_,_,read,mt,ht,ta,_,_,_,da,ball,uu,minus,_,_⟩ :=
    thermal_reading w kc lp xd
  have es := (ag_rows w am_refl (ap_unique w xr xx) am_refl).mp er
  obtain ⟨_,_,_,hm⟩ := (zonal_coordinate (sign:=true) w xx am_refl es).mp read
  have pt := inverse_positive w (ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w es)) ht
  obtain ⟨_,ts,_⟩ := am_total w (ad_axis w (am_reverse w ht)) s
  refine ⟨u,m,t,uu,mt,pt,am_move w ts am_refl am_refl
    (am_rev (am_assoc w (am_reverse w ht) hm am_one_left ts)),?_⟩
  intro v vv
  have sh := (shell_equations (p:=e) w vv).2.mpr (an_swap w mt)
  exact ⟨(hs_ball w sh).mpr ((hs_ball w minus).mp ball),x,d,ux,xd,
    (lp v v d).mpr ((hs_partner w).mpr ⟨t,a,sh,ta,.inr (am_reverse w da)⟩)⟩

/-- The unit and its compact diagonal give enough room for
    both pairings on the matched shells of the same input. -/
theorem thermal_pair_shells (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (unit : U' e) (ud : U' d) (ed : K e e d)
    (sq : ro_real_square Q e o a)
    (aa : IntrinsicSum Q a a i) (ii : IntrinsicSum Q i i e)
    (bb : IntrinsicSum Q b b j) (jb : IntrinsicSum Q j b e) :
    ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧
    ∃ u h m B, ap_value Q e o u u h ∧ MatchedRows Q e o K L U' u ∧
      am_mul Q e o h m B ∧ ro_less Q e o a B ∧ ro_less Q e o b B ∧
      ∀ v, ap_value Q e o v v m → MatchedRows Q e o K L U' v := by
  have one := ap_scalar w am_unit
  obtain ⟨u,h,l,uu,hl,pl,le,matchU⟩ := thermal_pair_sphere w kc lp unit one
  have half := (ag_rows w am_refl ((am_cancel w pl.2
    (am_one_right w (ad_axis w le)) le).mp am_refl) am_refl).mp hl
  obtain ⟨r,base,_,rr,rc⟩ := (hs_compact w).mp ((kc _ _ _).mp ed)
  have two := (shell_equations (m:=o) w one).1.mp base
  obtain ⟨s,g,dd,_,rg,ng,gz⟩ := thermal_radius_step w one two rr rc
  have high : ro_less Q e o r s := ⟨g,⟨ng,fun z => am_one_live w (gz.mp z)⟩,rg⟩
  obtain ⟨_,m,t,_,mt,pt,ts,matchV⟩ := thermal_pair_sphere w kc lp ud dd
  obtain ⟨na,nb,B,hm,ap,bp⟩ := thermal_pair_window w two high half mt pt ts sq aa ii bb jb
  exact ⟨na,nb,u,h,m,B,uu,matchU u uu,hm,ap,bp,matchV⟩

#print axioms thermal_pair_sphere
#print axioms thermal_pair_shells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
