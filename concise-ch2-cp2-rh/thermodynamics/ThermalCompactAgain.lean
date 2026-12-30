import ThermalInsideRoot
import ThermalTurnSmall
import ThermalPartnerTransport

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

/-- A compact cell in a returning collection is produced again
    after two steps in any returning collection with larger radii.
    The small case prints the answer on the partner face first.
    The other case prints two factors on the partner face. -/
theorem thermal_compact_again (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {U' V' : X → Prop} (back : PairPass Q e o K L U' U') (loop : PairPass Q e o K L V' V')
    (cof : ∀ x r, U' x → ap_value Q e o x x r → InsideRadii Q e o V' r)
    (ux : U' x) (uy : U' y) (out : K x y h) :
    PairedOutputs Q e o K L (PairedOutputs Q e o K L V') h := by
  obtain ⟨z,xy,a,l,base,aa0,al⟩ := (kc _ _ _).mp out
  obtain ⟨_,cube⟩ := thermal_pass_cube w kc lp back ux uy xy
  obtain ⟨u,c,n,t,b,d,uc,cz,uu,ub,tr,pt,tt,i,nn,id'⟩ := thermal_turn_root w cube
  obtain ⟨j,sq,_⟩ := am_total w uu.1 n
  obtain ⟨k,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  have pn := ro_diag w uu
  have pj := ro_product w pn pn sq
  have pk := ro_add w pj pj jj
  have cut : RadialLe Q e o k e ∨ RadialLe Q e o e k := by
    rcases ro_total w (ro_self w pk) (ro_self w (ro_unit w).1) with eq|lt|gt
    · exact .inl (thermal_le_same w eq)
    · exact .inl (thermal_weak lt)
    exact .inr (thermal_weak gt)
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨_,yy,_⟩ := ap_total w y y
  have hr := cof _ _ ux xx
  rcases cut with small|large
  · obtain ⟨_,_,_,_,_,_,ab,sum,gap,pg,count,bg,ev,aa,mb⟩ :=
      thermal_turn_small w two sq jj pn small uu uc cz base
    obtain ⟨_,_,vx,_⟩ := hr
    have fit := thermal_inside_le w mb (thermal_inside_count w kc loop vx count)
    have partner := thermal_inside_emit w ee kc lp loop two fit aa ab sum gap pg count bg ev (show hs_cube Q e o a h from ⟨l,aa0,al⟩)
    have step : PairPass Q e o K L V' (PairedOutputs Q e o K L V') :=
      thermal_pass_step (fun _ => Iff.rfl)
    exact .inr (thermal_partner_transport w ee kc lp (thermal_pass_radii w kc step) h partner)
  obtain ⟨_,_,_,gap,pg,count,bg,ev⟩ := thermal_turn_large w two nn sq jj pn large pt tt id'
  have fit := thermal_inside_root w kc loop xx yy hr (cof _ _ uy yy) xy uc cz uu
  obtain ⟨s,us,rs⟩ := denominator_cube w (ad_axis w uc)
  obtain ⟨v,bv,_⟩ := denominator_cube w (am_star_axis w (am_star_rev w ub))
  have first := thermal_inside_emit w ee kc lp loop two fit uu ub tr gap pg count bg ev us
  obtain ⟨_,mul,_⟩ := am_total w (ad_axis w uc) b
  have un := am_move w mul am_refl am_refl (ap_unique w (hs_pair_product w (am_star_rev w ub) mul) uu)
  have bb := hs_pair_product w ub (aq_comm w un (am_star_axis w (am_star_rev w ub)))
  have other := thermal_inside_emit w ee kc lp loop two fit bb (am_star_rev w ub)
    (an_swap w tr) gap pg count bg ev bv
  obtain ⟨_,ss,_⟩ := am_total w rs s
  have sz := am_move w ss am_refl am_refl (cube_same w (hs_cube_product w us us uc ss) cz)
  exact .inl ⟨s,v,.inr first,.inr other,
    (kc _ _ _).mpr ⟨z,hs_pair_product w (cube_adjoint w ub us bv) sz,a,l,base,aa0,al⟩⟩

#print axioms thermal_compact_again
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
