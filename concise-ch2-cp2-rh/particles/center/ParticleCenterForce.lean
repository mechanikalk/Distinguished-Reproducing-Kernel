import ParticleCenterAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The pure cube fixes its zero line. On the complementary line the
    pure cube is nonzero and the mixed cube vanishes. Both lines are
    therefore preserved. Their phases agree at a common unit input. -/
theorem particle_center_force (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pd : PowerSpace Q e o K t D') (pu : PowerSpace Q e o K t U')
    (fx : F' x e) (gx : G' x e) (dx : D' x e) (ux : U' x e)
    (ff : SectionProduct Q e o F' F' A') (fa : SectionProduct Q e o F' A' D')
    (ga : SectionProduct Q e o G' A' U')
    (ck : TableAction K R') (pure : SectionMove R' D' D') (mixed : SectionMove R' U' U') :
    ∃ a, hs_cube Q e o a e ∧ Equivalent R' (am_mul Q e o a) := by
  obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
  have swap : PlaneFrame Q e o e v u :=
    ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
  have za := particle_orbit_product_zero w kc two three pf.1 pf.1 pa.1 ff
  have zd := particle_orbit_product_zero w kc two three pf.1 pa.1 pd.1 fa
  have zu := particle_orbit_product_zero w kc two three pg.1 pa.1 pu.1 ga
  have blankF : ∀ z, R' v z → F' z o := by
    intro z vz
    have fv := (first v o).mpr swap.2.2.2
    rcases (zd z).mp ((pure vz o).mp ((zd v).mpr (.inl fv))) with l|l
    · exact l
    exact ((za z).mp l).elim (fun h => h) (fun h => h)
  have blankG : ∀ z, R' u z → G' z o := by
    intro z uz
    have gu := (second u o).mpr frame.2.2.2
    rcases (zu z).mp ((mixed uz o).mp ((zu u).mpr (.inl gu))) with l|l
    · exact l
    have du := (pure uz o).mpr ((zd z).mpr (.inr l))
    have fu := (first u e).mpr frame.2.1
    have au := particle_line_unit_product w kc two three pa.1 ff fu fu
    have de := particle_line_unit_product w kc two three pd.1 fa fu au
    exact False.elim (frame.1 (particle_section_single w kc two three pd.1 de du))
  obtain ⟨a,⟨c,star,unit⟩,fr⟩ := particle_center_axis w kc lp frame first ck blankF
  obtain ⟨b,⟨_,_,other⟩,gr⟩ := particle_center_axis w kc lp swap second ck blankG
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨i,fi⟩ := pair.1.1 y
  obtain ⟨j,gj⟩ := pair.2.1.1 y
  have fy := particle_section_rows w kc pf.1 fi
    (am_congr w (fr x y e i xy fx fi) (am_one_right w (ad_axis w unit)) am_refl am_refl)
  have gy := particle_section_rows w kc pg.1 gj
    (am_congr w (gr x y e j xy gx gj) (am_one_right w (ad_axis w other)) am_refl am_refl)
  obtain ⟨l,al⟩ := (particle_span w kc two three pa.1 y).1
  have aa := ff y a a l fy fy al
  have ac := fa y a l e fy al ((pure xy e).mp dx)
  have bc := ga y b l e gy al ((mixed xy e).mp ux)
  have live : ¬ SameRow Q l o := fun h => am_one_live w ((am_zero w ac).mpr (.inr h))
  have ba := (am_cancel w live (am_reverse w bc) (am_reverse w ac)).mpr am_refl
  have central := hs_phase_central w kc lp star unit (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have one := rpow_one w (ad_axis w unit)
  exact ⟨a,⟨l,aa,ac⟩,particle_factor_unique w kc lp pair ck central.1 fr gr
    (particle_joint_scalar_gain w kc two three self pf one)
    (particle_joint_scalar_gain w kc two three self pg one) am_refl ba⟩

#print axioms particle_center_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
