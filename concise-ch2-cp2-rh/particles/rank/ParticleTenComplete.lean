import ParticleTen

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

variable {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X}
variable {u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ : X}
variable {y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ : X}

theorem particle_plane_agree (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F') (sec' : SectionSpan Q e o (fun _ => True) K G')
    (first : PlaneExpansion Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉)
    (second : PlaneExpansion Q e o f G' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉)
    (same : SameRow Q v₀ u₀ ∧ SameRow Q v₁ u₁ ∧ SameRow Q v₂ u₂ ∧ SameRow Q v₃ u₃ ∧ SameRow Q v₄ u₄ ∧
      SameRow Q v₅ u₅ ∧ SameRow Q v₆ u₆ ∧ SameRow Q v₇ u₇ ∧ SameRow Q v₈ u₈ ∧ SameRow Q v₉ u₉) : Equivalent F' G' := by
  obtain ⟨m₀,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉⟩ := same
  intro x z
  obtain ⟨_,_,point⟩ := particle_frame_at w x
  obtain ⟨_,_,_,_,_,_,_,terms⟩ := particle_plane_terms w point.1 point.2.1
  obtain ⟨_,_,_,lin,quad,cub,ray⟩ := first _ _ _ _ _ _ _ _ _ _ point terms
  obtain ⟨_,_,_,lin',quad',cub',ray'⟩ := second _ _ _ _ _ _ _ _ _ _ point terms
  have yy := particle_blend_same w (particle_blend_move w lin ⟨m₁,m₂,am_refl,am_refl⟩) lin'
  have zz := particle_blend_same w (particle_blend_move w quad ⟨m₃,m₄,m₅,am_refl⟩) quad'
  have ww := particle_blend_same w (particle_blend_move w cub ⟨m₆,m₇,m₈,m₉⟩) cub'
  obtain ⟨u,fu⟩ := (particle_span w kc two three sec x).1
  obtain ⟨v,gv⟩ := (particle_span w kc two three sec' x).1
  have uv := particle_ray_same w
    (particle_ray_rows w (ray e x u am_one_left fu) ⟨m₀,yy,zz,ww⟩) (ray' e x v am_one_left gv)
  exact ⟨fun fz => particle_section_rows w kc sec' gv
      (am_trans (am_rev uv) (particle_section_single w kc two three sec fu fz)),
    fun gz => particle_section_rows w kc sec fu
      (am_trans uv (particle_section_single w kc two three sec' gv gz))⟩

/-- The measured coordinates at the unit slice distinguish
    arbitrary compact sections on the entire carrier. -/
theorem particle_ten_complete (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∀ F', SectionSpan Q e o (fun _ => True) K F' → ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉,
      PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧ SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
      ∀ G', SectionSpan Q e o (fun _ => True) K G' → ∀ u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉,
        SectionReadout Q e o f G' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ →
        (Equivalent F' G' ↔ SameRow Q v₀ u₀ ∧ SameRow Q v₁ u₁ ∧ SameRow Q v₂ u₂ ∧ SameRow Q v₃ u₃ ∧ SameRow Q v₄ u₄ ∧
      SameRow Q v₅ u₅ ∧ SameRow Q v₆ u₆ ∧ SameRow Q v₇ u₇ ∧ SameRow Q v₈ u₈ ∧ SameRow Q v₉ u₉) := by
  intro F' sec
  obtain ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,exp⟩ := particle_plane_span w kc two three sec
  have read := particle_plane_read w exp
  refine ⟨v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇,v₈,v₉,axis,read,?_⟩
  intro G' sec' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ test
  constructor
  · intro eq
    apply particle_readout_unique w kc two three sec read
    intro s x point
    obtain ⟨_,_,_,ray,lin,quad,cub⟩ := test s x point
    exact ⟨_,_,_,fun a b c ax fb => ray a b c ax ((eq b c).mp fb),lin,quad,cub⟩
  intro same
  obtain ⟨m₀,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉⟩ := same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,other⟩ := particle_plane_span w kc two three sec'
  obtain ⟨n₀,n₁,n₂,n₃,n₄,n₅,n₆,n₇,n₈,n₉⟩ :=
    particle_readout_unique w kc two three sec' test (particle_plane_read w other)
  exact particle_plane_agree w kc two three sec sec' exp other
    ⟨am_trans m₀ n₀,am_trans m₁ n₁,am_trans m₂ n₂,am_trans m₃ n₃,am_trans m₄ n₄,
      am_trans m₅ n₅,am_trans m₆ n₆,am_trans m₇ n₇,am_trans m₈ n₈,am_trans m₉ n₉⟩

#print axioms particle_plane_agree
#print axioms particle_ten_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
