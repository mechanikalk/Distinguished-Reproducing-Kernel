import ParticleReadout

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

variable {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X}
variable {u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ : X}
variable {y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉ : X}

theorem particle_readout_compare (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (aa : SectionSpan Q e o (fun _ => True) K A') (bb : SectionSpan Q e o (fun _ => True) K B')
    (cc : SectionSpan Q e o (fun _ => True) K C') (dd : SectionSpan Q e o (fun _ => True) K D')
    (parts : RayParts Q e o F' A' B' C' D')
    (read : SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉)
    (a : SectionChart Q e o f A' u₀ o o o) (b : SectionChart Q e o f B' u₁ u₂ o o)
    (c : SectionChart Q e o f C' u₃ u₄ u₅ o) (d : SectionChart Q e o f D' u₆ u₇ u₈ u₉) :
    SameRow Q v₀ u₀ ∧ SameRow Q v₁ u₁ ∧ SameRow Q v₂ u₂ ∧ SameRow Q v₃ u₃ ∧ SameRow Q v₄ u₄ ∧
      SameRow Q v₅ u₅ ∧ SameRow Q v₆ u₆ ∧ SameRow Q v₇ u₇ ∧ SameRow Q v₈ u₈ ∧ SameRow Q v₉ u₉ := by
  obtain ⟨x,y,z,t'⟩ := particle_readout_charts w read parts
  obtain ⟨m₀,_⟩ := particle_chart_unique w kc two three aa x a
  obtain ⟨m₁,m₂,_⟩ := particle_chart_unique w kc two three bb y b
  obtain ⟨m₃,m₄,m₅,_⟩ := particle_chart_unique w kc two three cc z c
  obtain ⟨m₆,m₇,m₈,m₉⟩ := particle_chart_unique w kc two three dd t' d
  exact ⟨m₀,m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉⟩

theorem particle_readout_unique (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sec : SectionSpan Q e o (fun _ => True) K F')
    (first : SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉)
    (second : SectionReadout Q e o f F' u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉) :
    SameRow Q v₀ u₀ ∧ SameRow Q v₁ u₁ ∧ SameRow Q v₂ u₂ ∧ SameRow Q v₃ u₃ ∧ SameRow Q v₄ u₄ ∧
      SameRow Q v₅ u₅ ∧ SameRow Q v₆ u₆ ∧ SameRow Q v₇ u₇ ∧ SameRow Q v₈ u₈ ∧ SameRow Q v₉ u₉ := by
  obtain ⟨_,_,_,_,aa,bb,cc,dd,_,_,_,_,parts,_⟩ := (particle_direct_sum w kc two three).1 F' sec
  obtain ⟨x,y,z,t'⟩ := particle_readout_charts w second parts
  exact particle_readout_compare w kc two three aa bb cc dd parts first x y z t'

/-- All ten positions can be set independently in one section. -/
theorem particle_ten_realize (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (axis : PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉) :
    ∃ F', SectionSpan Q e o (fun _ => True) K F' ∧ SectionReadout Q e o f F' v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆,r₇,r₈,r₉⟩ := axis
  obtain ⟨one,second,last⟩ := particle_block_realize w kc two three
  obtain ⟨A',aa,pa,a⟩ := particle_constant_section w kc two three r₀
  obtain ⟨B',bb,pb,b⟩ := one _ _ r₁ r₂
  obtain ⟨C',cc,pc,c⟩ := second _ _ _ r₃ r₄ r₅
  obtain ⟨D',dd,pd,d⟩ := last _ _ _ _ r₆ r₇ r₈ r₉
  obtain ⟨F',sec,parts⟩ := particle_parts_join w kc two three aa bb cc dd pa pb pc pd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,exp⟩ := particle_plane_span w kc two three sec
  have read := particle_plane_read w exp
  have same := particle_readout_compare w kc two three aa bb cc dd parts read a
    ((particle_block_chart (c:=o) (d:=o) w).1 b) ((particle_block_chart (d:=o) w).2.1 c)
    ((particle_block_chart w).2.2 d)
  exact ⟨F',sec,particle_readout_rows w read same⟩

#print axioms particle_readout_compare
#print axioms particle_readout_unique
#print axioms particle_ten_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
