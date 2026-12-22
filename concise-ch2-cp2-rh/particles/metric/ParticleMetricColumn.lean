import ParticleCyclicReturn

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


/-- The quadratic coefficient of a compact column on every ray. -/
def QuadraticColumn (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (r y : X) (H' : X → X → Prop) : Prop :=
  PowerSpace Q e o K r H' ∧
    ∀ x a b c d, RayLaw Q e o (fun u z => K u y z) x a b c d → H' x c

/-- Every column has one such component up to pointwise equivalence. -/
theorem particle_metric_column (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (y : X) :
    ∃ H', QuadraticColumn Q e o K r y H' ∧
      ∀ I', QuadraticColumn Q e o K r y I' → Equivalent H' I' := by
  have sec := particle_column Q e o K y
  obtain ⟨_,turn⟩ := turn_exists w
  obtain ⟨_,_,H',_,_,_,sh,_,_,_,power,_,take,_⟩ :=
    particle_components w kc two three sec turn
  have col : QuadraticColumn Q e o K r y H' :=
    ⟨⟨sh,power⟩,fun _ _ _ _ _ law => (take _ _ _ _ _ law).2.2.1⟩
  refine ⟨H',col,?_⟩
  intro I' other x z
  obtain ⟨_,_,_,_,law⟩ := (particle_span w kc two three sec x).2
  have hx := col.2 _ _ _ _ _ law
  have ix := other.2 _ _ _ _ _ law
  exact ⟨fun hz => particle_section_rows w kc other.1.1 ix
      (particle_section_single w kc two three sh hx hz),
    fun iz => particle_section_rows w kc sh hx
      (particle_section_single w kc two three other.1.1 ix iz)⟩

/-- Its value is three times the square of the recovered pairing. -/
theorem particle_metric_value (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (col : QuadraticColumn Q e o K r y H') (xy : ap_value Q e o x y a)
    (aa : am_mul Q e o a a b) (tb : am_mul Q e o t b c) : H' x c := by
  obtain ⟨_,ab,_⟩ := am_total w xy.1 b
  obtain ⟨_,ta,_⟩ := am_total w (ad_axis w tb) a
  exact col.2 _ _ _ _ _ (particle_column_law w kc two three xy aa ab ta tb)

/-- Exchanging the arguments conjugates the quadratic reading. -/
theorem particle_metric_conjugate (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (col : QuadraticColumn Q e o K r y H') (other : QuadraticColumn Q e o K r x I')
    (hx : H' x a) (iy : I' y b) : am_star Q e o a b := by
  obtain ⟨i,xy,_⟩ := ap_total w x y
  obtain ⟨j,yx,_⟩ := ap_total w y x
  have ij := aq_star w xy yx
  have tt := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have rt := am_star_axis w tt
  obtain ⟨l,ii,_⟩ := am_total w xy.1 i
  obtain ⟨m,jj,_⟩ := am_total w yx.1 j
  obtain ⟨_,tl,_⟩ := am_total w rt l
  obtain ⟨_,tm,_⟩ := am_total w rt m
  have ha := particle_metric_value w kc two three col xy ii tl
  have ib := particle_metric_value w kc two three other yx jj tm
  exact am_star_move w (particle_grade_star_mul w tt (particle_grade_star_mul w ij ij ii jj) tl tm)
    (particle_section_single w kc two three col.1.1 ha hx)
    (particle_section_single w kc two three other.1.1 ib iy)

#print axioms QuadraticColumn
#print axioms particle_metric_column
#print axioms particle_metric_value
#print axioms particle_metric_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
