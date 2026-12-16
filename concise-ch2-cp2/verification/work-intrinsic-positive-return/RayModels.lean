import RayInside

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

open Probes (Entries)
open NativeIncidencePlane (Origin)
open RayCycle
open CycleForms (boost compact act)

/-- A retained comparison on the carrier gives the common homogeneous
    operator. In the reverse direction any commuting square root suffices. -/
theorem retained_operator (F : Type) [Fld F] :
    (let K := Entries (compactPoint (F:=F))
     let Q := Links K
     ∃ x z y u a, ¬ Origin Q x ∧ Cycle.Exchange Q pe pf x z ∧
       Cycle.Plane Q pe pf po x y ∧ Cycle.Plane Q pe pf po y u ∧
       K x z a ∧ K y z a ∧ K u z a) ↔
    ∃ J : P3 F → P3 F, (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ x, J (J x) = act (-𝟙) x) := by
  have r := (ReflectionExamples.model_frame F).1
  refine Iff.trans ?_ (central_test F).symm
  constructor
  · rintro ⟨x,z,y,u,a,nx,s,t,t',k,l,m⟩
    have spread := (retain_two r nx s t t').mp ⟨a,k,l,m⟩
    exact (ray_test r).mp ⟨x,y,nx,t,(disjoint_iff_spread r nx t).mpr spread⟩
  intro pair
  obtain ⟨x,z,y,u,a,_,nx,w⟩ := (fixed_states r).mpr ((Cycle.roots r).mp pair)
  exact ⟨x,z,y,u,a,nx,w⟩

/-- No additional angular, field-extension or growth hypothesis
    is needed for this model witness. -/
theorem retained_complex :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let Q := Links K
    WholeComparison K ∧ Range.Unique K ∧ Release.Expands K K ∧
    History.Continues K pe pf po ∧
    ∃ x z y u a, (∀ S, Range.Fixed K S → S x ∧ S z ∧ S y ∧ S u ∧ S a) ∧
      ¬ Origin Q x ∧ Cycle.Exchange Q pe pf x z ∧ Cycle.Plane Q pe pf po x y ∧
      Cycle.Plane Q pe pf po y u ∧ K x z a ∧ K y z a ∧ K u z a := by
  have r := Euclid.thermal.1
  have pair := (product_test _).mp ⟨_,Euclid.complex_map⟩
  exact ⟨Euclid.radial_unique.1,Euclid.radial_unique.2.1,Euclid.thermal.2.1,
    History.persistence r,(fixed_states r).mpr ((Cycle.roots r).mp pair)⟩

/-- Even a unique nonempty radial fixed state containing every point
    can fail retention everywhere off the origin. -/
theorem unique_without_retention :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      let Q := Links K
      Separation D ∧ Range.Unique K ∧ (∀ x, Range.Generated K x) ∧
      Release.Expands K K ∧ History.Continues K pe pf po ∧
      ¬ ∃ x z y u a, ¬ Origin Q x ∧ Cycle.Exchange Q pe pf x z ∧
        Cycle.Plane Q pe pf po x y ∧ Cycle.Plane Q pe pf po y u ∧
        K x z a ∧ K y z a ∧ K u z a := by
  obtain ⟨D,inst,_,_,_,sep,_,_,_,uniq,all,_⟩ := PhaseGrowth.bounded_six
  refine ⟨D,inst,sep,uniq,all,Release.expands sep.1 (fun _ _ _ => Iff.rfl),
    History.persistence sep.2.1,?_⟩
  intro keep
  obtain ⟨d,good⟩ := (product_test D).mpr ((central_test D).mp ((retained_operator D).mp keep))
  obtain ⟨a,eq,_⟩ := (CycleForms.exact_iff d).mp good
  exact sep.2.2.2.1 a eq

#print axioms retained_operator
#print axioms retained_complex
#print axioms unique_without_retention
end Concise.FieldModel.AngularRead
