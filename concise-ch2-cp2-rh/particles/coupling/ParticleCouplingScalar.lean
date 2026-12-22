import ParticleCenterReturn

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

/-- Comparing each of the two shared products before and after a
    motion forces preservation of both coordinate lines. The mixed
    product at a common unit input then identifies their two phases. -/
theorem particle_coupling_scalar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C')
    (fx : F' x e) (gx : G' x e) (ck : TableAction K R')
    (firstEq : ∀ x y a b u v z, R' x y → F' x a → G' x b → B' y u → A' y v →
      am_mul Q e o a u z → am_mul Q e o b v z)
    (secondEq : ∀ x y a b u v z, R' x y → F' x a → G' x b → C' y u → B' y v →
      am_mul Q e o a u z → am_mul Q e o b v z) :
    ∃ s, NormAt Q e o s e ∧ Equivalent R' (am_mul Q e o s) := by
  have frame := particle_primitive_basis w
  have swap : PlaneFrame Q e o e f e :=
    ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
  have blankF : ∀ z, R' f z → F' z o := by
    intro z fz
    obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 z).1
    obtain ⟨v,av⟩ := (particle_span w kc two three pa.1 z).1
    have ev := firstEq f z o e u v o fz ((first f o).mpr swap.2.2.2)
      ((second f e).mpr frame.2.2.1) bu av am_zero_left
    have az := particle_section_rows w kc pa.1 av (am_congr w am_one_left ev am_refl am_refl)
    exact ((particle_orbit_product_zero w kc two three pf.1 pf.1 pa.1 ff z).mp az).elim
      (fun h => h) (fun h => h)
  have blankG : ∀ z, R' e z → G' z o := by
    intro z ez
    obtain ⟨u,cu⟩ := (particle_span w kc two three pc.1 z).1
    obtain ⟨v,bv⟩ := (particle_span w kc two three pb.1 z).1
    have ov := secondEq e z e o u v u ez ((first e e).mpr frame.2.1)
      ((second e o).mpr frame.2.2.2) cu bv am_one_left
    have cz := particle_section_rows w kc pc.1 cu ((am_zero w ov).mpr (.inl am_refl))
    exact ((particle_orbit_product_zero w kc two three pg.1 pg.1 pc.1 gg z).mp cz).elim
      (fun h => h) (fun h => h)
  obtain ⟨a,⟨c,star,unit⟩,fr⟩ := particle_center_axis w kc lp frame first ck blankF
  obtain ⟨b,⟨_,_,other⟩,gr⟩ := particle_center_axis w kc lp swap second ck blankG
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨i,fi⟩ := pair.1.1 y
  obtain ⟨j,gj⟩ := pair.2.1.1 y
  have fy := particle_section_rows w kc pf.1 fi
    (am_congr w (fr x y e i xy fx fi) (am_one_right w (ad_axis w unit)) am_refl am_refl)
  have gy := particle_section_rows w kc pg.1 gj
    (am_congr w (gr x y e j xy gx gj) (am_one_right w (ad_axis w other)) am_refl am_refl)
  obtain ⟨u,bu⟩ := (particle_span w kc two three pb.1 y).1
  obtain ⟨v,av⟩ := (particle_span w kc two three pa.1 y).1
  have ev := firstEq x y e e u v u xy fx gx bu av am_one_left
  have vu := am_congr w am_one_left ev am_refl am_refl
  have live : ¬ SameRow Q a o := fun h => am_one_live w ((am_zero w unit).mpr (.inl h))
  have ba := (am_cancel w live (fg y a b u fy gy bu) (ff y a a v fy fy av)).mpr (am_rev vu)
  have central := hs_phase_central w kc lp star unit (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have one := rpow_one w (ad_axis w unit)
  exact ⟨a,⟨c,star,unit⟩,particle_factor_unique w kc lp pair ck central.1 fr gr
    (particle_joint_scalar_gain w kc two three self pf one)
    (particle_joint_scalar_gain w kc two three self pg one) am_refl ba⟩

#print axioms particle_coupling_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
