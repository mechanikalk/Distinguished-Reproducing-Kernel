import ParticlePairReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- For H = a + F, form H² as aH + (aF + F²). Only the given
    square needs a witness in the compact span. -/
theorem particle_square_shift (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sh : SectionSpan Q e o (fun _ => True) K H') (ra : Aligned Q e a)
    (shift : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z)
    (square : ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o F' F' G') :
    ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G' := by
  obtain ⟨G',sg,sq⟩ := square
  refine ⟨SectionAdd Q (SectionScale Q e o a H')
    (SectionAdd Q (SectionScale Q e o a F') G'),?_,?_⟩
  · intro S col mul add eq
    exact add _ _ (mul a H' ra (sh S col mul add eq))
      (add _ _ (mul a F' ra (sf S col mul add eq)) (sg S col mul add eq))
  rintro x u v z hu hv ⟨p,j,⟨h,hh,ah⟩,⟨q,s,⟨y,fy,ay⟩,gs,qs⟩,pj⟩
  have law := an_group w
  have ry := particle_section_aligned w kc sf fy
  obtain ⟨_,yv,_⟩ := am_total w ry v
  have sum := ag_distrib w (shift x y v fy hv) (aq_comm w ay ry) (sq x y y s fy fy gs) yv
  have yj := am_move w yv am_refl am_refl (law.single sum qs)
  have av := am_move w ah am_refl (particle_section_single w kc two three sh hh hv) am_refl
  obtain ⟨_,uv,_⟩ := am_total w (particle_section_aligned w kc sh hu) v
  exact am_move w uv am_refl am_refl
    (law.single (ad_right w law (shift x y u fy hu) av yj uv) pj)

/-- The inverse translation recovers the initial square test, including
    when the offset or the original section vanishes. -/
theorem particle_square_translate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sh : SectionSpan Q e o (fun _ => True) K H') (ra : Aligned Q e a)
    (shift : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z) :
    (∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o F' F' G') ↔
      ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G' := by
  obtain ⟨b,ab,ba⟩ := (an_group w).inverse a
  have rb := az_diff_axis w ra (am_null w) ab
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have back : ∀ x z y, H' x z → F' x y → IntrinsicSum Q b z y :=
    fun x z y hz fy => az_rotate w ba (shift x y z fy hz) (zero y).1
  exact ⟨particle_square_shift w kc two three sf sh ra shift,
    particle_square_shift w kc two three sh sf rb back⟩

/-- Subtract the origin reading using the compact column at the origin.
    The centered section has the same square test as the given section. -/
theorem particle_square_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H') :
    ∃ a F', H' o a ∧ SectionSpan Q e o (fun _ => True) K F' ∧ F' o o ∧
      (∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z) ∧
      ((∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o H' H' G') ↔
        ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ SectionProduct Q e o F' F' G') := by
  obtain ⟨a,oa⟩ := (particle_span w kc two three sh o).1
  have ra := particle_section_aligned w kc sh oa
  obtain ⟨b,ab,ba⟩ := (an_group w).inverse a
  have rb := az_diff_axis w ra (am_null w) ab
  let F' := SectionAdd Q (SectionScale Q e o b (fun x z => K x o z)) H'
  have sf : SectionSpan Q e o (fun _ => True) K F' := fun S col mul add eq =>
    add _ _ (mul b _ rb (particle_column Q e o K o S col mul add eq)) (sh S col mul add eq)
  have read : ∀ x z y, H' x z → IntrinsicSum Q b z y → F' x y :=
    fun x z _ hz bz => ⟨b,z,⟨e,(kc x o e).mpr (ac_unit w (ap_null w (ra_origin w) x)).1,
      am_one_right w rb⟩,hz,bz⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have shift : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z := by
    intro x y z fy hz
    obtain ⟨u,bz⟩ := (an_group w).reversible.toProbeSum.total b z
    have uy := particle_section_single w kc two three sf (read x z u hz bz) fy
    exact (ag_rows w am_refl uy am_refl).mp (az_rotate w ab bz (zero z).1)
  exact ⟨a,F',oa,sf,read o a o oa ba,shift,
    (particle_square_translate w kc two three sf sh ra shift).symm⟩

/-- Any two names of the origin reading give the same centered graph.
    Cancellation first identifies output rows, then the section graphs
    contain every representative of those rows. -/
theorem particle_square_center_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (oa : H' o a) (ob : H' o b)
    (first : ∀ x y z, F' x y → H' x z → IntrinsicSum Q a y z)
    (second : ∀ x y z, G' x y → H' x z → IntrinsicSum Q b y z) :
    SameRow Q a b ∧ Equivalent F' G' := by
  have ab := particle_section_single w kc two three sh oa ob
  refine ⟨ab,?_⟩
  intro x y
  obtain ⟨z,hz⟩ := (particle_span w kc two three sh x).1
  have agree : ∀ u v, F' x u → G' x v → SameRow Q u v :=
    fun u v fu gv => (an_group w).cancel
      ((ag_rows w ab am_refl am_refl).mp (first x u z fu hz)) (second x v z gv hz) am_refl
  obtain ⟨u,fu⟩ := (particle_span w kc two three sf x).1
  obtain ⟨v,gv⟩ := (particle_span w kc two three sg x).1
  exact ⟨fun fy => particle_section_rows w kc sg gv (am_rev (agree y v fy gv)),
    fun gy => particle_section_rows w kc sf fu (agree u y fu gy)⟩

#print axioms particle_square_shift
#print axioms particle_square_translate
#print axioms particle_square_center
#print axioms particle_square_center_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
