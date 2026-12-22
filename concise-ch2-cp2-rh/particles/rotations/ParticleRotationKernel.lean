import ParticleMixingReturn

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


/-- Fixing a spanning triple fixes every quadratic. The zero lines of
    a square and a mixed product then force equal gains of square one. -/
theorem particle_rotation_kernel (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B')
    (fx : F' x e) (gx : G' x e)
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J') :
    let mix := fun (H' I' J' : X → X → Prop) (a b c : X) =>
      SectionAdd Q (SectionScale Q e o a H')
        (SectionAdd Q (SectionScale Q e o b I') (SectionScale Q e o c J'))
    let basis := fun (H' I' J' : X → X → Prop) =>
      (∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
        PowerSpace Q e o K r (mix H' I' J' a b c)) ∧
      ∀ D', PowerSpace Q e o K r D' →
        ∃ a b c, Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Equivalent (mix H' I' J' a b c) D' ∧
          ∀ u v w, Aligned Q e u → Aligned Q e v → Aligned Q e w → Equivalent (mix H' I' J' u v w) D' →
            SameRow Q a u ∧ SameRow Q b v ∧ SameRow Q c w
    basis H' I' J' →
    ∀ T', TableAction K T' →
      (SectionMove T' H' H' ∧ SectionMove T' I' I' ∧ SectionMove T' J' J' ↔
        ∃ a, am_mul Q e o a a e ∧ Equivalent T' (am_mul Q e o a)) := by
  intro mix basis span T' kt
  constructor
  · rintro ⟨mh,mi,mj⟩
    have all : ∀ D', PowerSpace Q e o K r D' → SectionMove T' D' D' := by
      intro D' pd
      obtain ⟨a,b,c,_,_,_,rep,_⟩ := span.2 D' pd
      have mv : SectionMove T' (mix H' I' J' a b c) (mix H' I' J' a b c) :=
        section_add (R:=T')
          (section_scale (R:=T') (F:=H') (G:=H') (a:=a) mh)
          (section_add (R:=T')
            (section_scale (R:=T') (F:=I') (G:=I') (a:=b) mi)
            (section_scale (R:=T') (F:=J') (G:=J') (a:=c) mj))
      intro p q pq z
      exact (rep p z).symm.trans ((mv pq z).trans (rep q z))
    obtain ⟨u,v,frame,first,second⟩ := (particle_resolution_labels w kc lp).mp pair
    have swap : PlaneFrame Q e o e v u :=
      ⟨frame.1,frame.2.2.1,frame.2.1,ap_swap w frame.2.2.2 am_star_zero⟩
    have za := particle_orbit_product_zero w kc two three pf.1 pf.1 pa.1 ff
    have zb := particle_orbit_product_zero w kc two three pf.1 pg.1 pb.1 fg
    have blankF : ∀ z, T' v z → F' z o := by
      intro z vz
      have fv := (first v o).mpr swap.2.2.2
      exact ((za z).mp ((all A' pa vz o).mp ((za v).mpr (.inl fv)))).elim (fun h => h) (fun h => h)
    have blankG : ∀ z, T' u z → G' z o := by
      intro z uz
      have gu := (second u o).mpr frame.2.2.2
      rcases (zb z).mp ((all B' pb uz o).mp ((zb u).mpr (.inr gu))) with l|l
      · have ao := (all A' pa uz o).mpr ((za z).mpr (.inl l))
        have fu := (first u e).mpr frame.2.1
        have au := particle_line_unit_product w kc two three pa.1 ff fu fu
        exact False.elim (frame.1 (particle_section_single w kc two three pa.1 au ao))
      exact l
    obtain ⟨a,⟨_,star,unit⟩,fr⟩ := particle_center_axis w kc lp frame first kt blankF
    obtain ⟨b,⟨_,_,other⟩,gr⟩ := particle_center_axis w kc lp swap second kt blankG
    obtain ⟨y,xy⟩ := kt.total x
    obtain ⟨i,fi⟩ := pair.1.1 y
    obtain ⟨j,gj⟩ := pair.2.1.1 y
    have fy := particle_section_rows w kc pf.1 fi
      (am_congr w (fr x y e i xy fx fi) (am_one_right w (ad_axis w unit)) am_refl am_refl)
    have gy := particle_section_rows w kc pg.1 gj
      (am_congr w (gr x y e j xy gx gj) (am_one_right w (ad_axis w other)) am_refl am_refl)
    have ax := particle_line_unit_product w kc two three pa.1 ff fx fx
    have bx := particle_line_unit_product w kc two three pb.1 fg fx gx
    have aa := ff y a a e fy fy ((all A' pa xy e).mp ax)
    have ab := fg y a b e fy gy ((all B' pb xy e).mp bx)
    have live : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w aa).mpr (.inl ao))
    have ba := (am_cancel w live ab aa).mpr am_refl
    have central := hs_phase_central w kc lp star unit (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)
    have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
    have one := rpow_one w (ad_axis w unit)
    exact ⟨a,aa,particle_factor_unique w kc lp pair kt central.1 fr gr
      (particle_joint_scalar_gain w kc two three self pf one)
      (particle_joint_scalar_gain w kc two three self pg one) am_refl ba⟩
  rintro ⟨a,aa,eq⟩
  have pow := rpow_succ (rpow_one w (ad_axis w aa)) two aa
  have all : ∀ D', PowerSpace Q e o K r D' → SectionMove T' D' D' := by
    intro D' pd
    have gain := particle_joint_scalar_gain w kc two three eq pd pow
    intro x y xy z
    exact (particle_factor_read w kc two three pd.1 (R':=T')).mpr
      (fun x y i j xy fi fj => am_congr w am_one_left (gain x y i j xy fi fj) am_refl am_refl) xy z
  exact ⟨all H' ph,all I' pi,all J' pj⟩

#print axioms particle_rotation_kernel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
