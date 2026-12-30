import ParticleProductGrade
import ParticleAffineMode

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

/-- An exchange profile on actual diagonals. Both the scale of
    the profile and its response label are left open. -/
def ExchangeReading (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U t k l : X) (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  SharedOperator Q e o K L 𝓣 ∧ ∃ I J N W, ExchangeMode Q e o K U t U k k t l I J N W ∧
    ∀ x a q s m B C D, DegreeRow Q e o K x a q s m B C D →
      ∀ z, OperatorRead Q e o K 𝓣 x z ↔ Blend Q e o m B C D I J N W z

/-- A witnessed change of a reading at some point. -/
def ChangesSection (Q : X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) : Prop :=
  ∃ F' G' x y z, 𝓣 F' G' ∧ F' x y ∧ G' x z ∧ ¬ SameRow Q y z

/-- A diagonal comparison with an arbitrary exchange profile
    already recovers the represented operator. The product
    constraint then fixes the initial value at the unit. -/
theorem particle_grade_normal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (reading : ExchangeReading Q e o K L U t k l 𝓣) (rule : ProductRule Q e o K L 𝓣) :
    OperatorMode Q e o K L U t k l 𝓣 := by
  obtain ⟨op,I,J,N,W,mode,test⟩ := reading
  have canonical := particle_weighted_operator w kc lp two three mode.1 mode.2.1 mode.2.2.1 mode.2.2.2.1
  have weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G' := by
    apply (particle_operator_tomography w kc lp two three four op canonical).mpr
    intro a order
    have ca := ((particle_order_range w kc two three four).mp order).1
    obtain ⟨x,q,s,m,B,C,D,row⟩ := particle_row_count w kc lp two three ca
    obtain ⟨⟨z,hit⟩,read⟩ := particle_operator_read w kc lp two three canonical (fun _ _ => Iff.rfl) row
    exact ⟨x,z,row.1,(test _ _ _ _ _ _ _ _ row z).mpr ((read z).mp hit),hit⟩
  have unit := particle_product_unit w kc lp two three four mode.1 mode.2.1 mode.2.2.1 mode.2.2.2.1 weights rule
  exact ⟨op,I,J,N,W,unit,mode,test⟩

/-- The joint test has precisely the constant profile and the
    first nonconstant profile. The converse covers every product
    of minimal family members that occurs in the span. -/
theorem particle_grade_selection (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    (ExchangeReading Q e o K L U t k l 𝓣 ∧ ProductRule Q e o K L 𝓣) ↔
      OperatorMode Q e o K L U t k l 𝓣 ∧ (SameRow Q l o ∨ SameRow Q l t) := by
  have compare : OperatorMode Q e o K L U t k l 𝓣 →
      (ProductRule Q e o K L 𝓣 ↔ SameRow Q l o ∨ SameRow Q l t) := by
    rintro ⟨op,I,J,N,W,unit,mode,test⟩
    have weights := (particle_operator_lift w kc lp two three four unit mode).2 _ op test
    have product := particle_product_iff w kc lp two three four third mode.1 mode.2.1 mode.2.2.1
      mode.2.2.2.1 weights
    have affine := (particle_affine_mode w kc lp two three four third twice neg rt unit mode).1
    exact ⟨fun rule => affine.mp (product.mp rule).2,
      fun labels => product.mpr ⟨unit,affine.mpr labels⟩⟩
  constructor
  · rintro ⟨reading,rule⟩
    have normalized := particle_grade_normal w kc lp two three four reading rule
    exact ⟨normalized,(compare normalized).mp rule⟩
  rintro ⟨normalized,labels⟩
  have rule := (compare normalized).mpr labels
  obtain ⟨op,I,J,N,W,_,mode,test⟩ := normalized
  exact ⟨⟨op,I,J,N,W,mode,test⟩,rule⟩

/-- At the zero label every output agrees with the input.
    Any other label changes an actual linear section. -/
theorem particle_grade_change (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (normalized : OperatorMode Q e o K L U t k l 𝓣) :
    ChangesSection Q 𝓣 ↔ ¬ SameRow Q l o := by
  obtain ⟨op,I,J,N,W,unit,mode,test⟩ := normalized
  have weights := (particle_operator_lift w kc lp two three four unit mode).2 _ op test
  obtain ⟨affine,initial⟩ := particle_affine_mode w kc lp two three four third twice neg rt unit mode
  constructor
  · rintro ⟨F',G',x,y,z,out,fy,gz,ne⟩ lo
    obtain ⟨d,id,jd,nd⟩ := affine.mpr (.inl lo)
    have ij := initial.mpr lo
    have dz := (an_group w).cancel id ((an_group w).reversible.toProbeSum.zero (ra_origin w) I).2 (am_rev ij)
    have je := am_trans (am_rev ij) unit
    have ne' := am_trans (am_rev ((rc_add_zero w dz).mp jd)) je
    have we := am_trans (am_rev ((rc_add_zero w dz).mp nd)) ne'
    have graph := particle_weighted_rows w ⟨unit,je,ne',we⟩ ((weights _ _).mp out)
    obtain ⟨_,_,_,_,ray,blend⟩ := graph.2.2 x z gz
    exact ne (particle_blend_same w
      ((particle_blend_ray w am_one_left am_one_left).mpr (ray e x y am_one_left fy)) blend)
  intro nl
  obtain ⟨F',_,_,ff,_,_,fe,_⟩ := particle_column_products w kc lp two three third
  obtain ⟨A',out,_,probe,_⟩ := particle_product_read w kc lp two three
    mode.1 mode.2.1 mode.2.2.1 mode.2.2.2.1 weights ff.1 fe
  exact ⟨F',A',e,e,J,out,fe,probe ff.2,fun ej => nl (initial.mp (am_trans unit ej))⟩

/-- Select the changing branch by a witnessed change, with no
    supplied normalization, order, or nonzero eigenvalue. -/
theorem particle_grade_changing (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U) :
    (ExchangeReading Q e o K L U t k l 𝓣 ∧ ProductRule Q e o K L 𝓣 ∧ ChangesSection Q 𝓣) ↔
      OperatorMode Q e o K L U t k l 𝓣 ∧ SameRow Q l t := by
  have choose := particle_grade_selection (𝓣:=𝓣) (l:=l) w kc lp two three four third twice neg rt
  constructor
  · rintro ⟨read,rule,change⟩
    obtain ⟨normal,labels⟩ := choose.mp ⟨read,rule⟩
    exact ⟨normal,labels.resolve_left ((particle_grade_change w kc lp two three four third twice neg rt normal).mp change)⟩
  rintro ⟨normal,lt⟩
  obtain ⟨read,rule⟩ := choose.mpr ⟨normal,.inr lt⟩
  have nt := roc_live w (rc_succ (count_one w) two) three
  exact ⟨read,rule,(particle_grade_change w kc lp two three four third twice neg rt normal).mpr
    (fun lo => nt (am_trans (am_rev lt) lo))⟩

#print axioms ExchangeReading
#print axioms ChangesSection
#print axioms particle_grade_normal
#print axioms particle_grade_selection
#print axioms particle_grade_change
#print axioms particle_grade_changing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
