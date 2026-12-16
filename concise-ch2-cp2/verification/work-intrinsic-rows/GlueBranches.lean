import GlueReturn
import GlueStanding

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

variable {A : (Pt F → F) → F}

/-- For each old candidate and any reproducing sum, construct the
    two continuations, contract them in both orders and compare with
    the sum in which each node is reused in both factors. -/
theorem contraction_test (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (cand : Candidate compactPoint negPoint po X U) :
    ∃ a b : F, U=sm a X ∧ a† = -a ∧ b† = -b ∧ a*b= -𝟙 ∧
      (∀ Y Z, route A (sm a) (sm b) Y Z=(compactPoint Y Z).1 ∧
        route A (sm b) (sm a) Y Z=(compactPoint Y Z).1) ∧
      Cone (route A (sm a) (sm a) pe pe + route A (sm b) (sm b) pe pe + -(cu two + cu two)) ∧
      (Recurrent compactPoint negPoint po X U ↔
        route A (sm a) (sm a) pe (sm (-𝟙) pe) +
          route A (sm b) (sm b) pe (sm (-𝟙) pe)=𝟘) ∧
      (Recurrent compactPoint negPoint po X U ↔
        route A (sm a) (sm a) pe pe + route A (sm b) (sm b) pe pe=cu two+cu two) := by
  obtain ⟨nx,a,na,sa,rfl⟩ := candidate_read.mp cand
  obtain ⟨b,_,sb,ab⟩ := skew_partner na sa
  have cross : a†*b=𝟙 := by rw [sa,neg_mul,ab,neg_neg]
  have iff : Recurrent compactPoint negPoint po X (sm a X) ↔ a=b := by
    refine Iff.trans ?_ (paired_equal ab)
    constructor
    · intro cell
      obtain ⟨_,c,sq,_,e⟩ := recurrent_read.mp cell
      rw [scalar_on_live nx e,sq]
    exact fun sq => recurrent_read.mpr ⟨nx,a,sq,sa,rfl⟩
  have keep := (route_reproduces pos law a b).mpr cross
  exact ⟨a,b,rfl,sa,sb,ab,fun _ _ => ⟨keep _ _,route_reverse pos law keep _ _⟩,
    route_excess pos law cross,iff.trans (route_zero pos law cross).symm,
    iff.trans (route_mass pos law cross).symm⟩

/-- Every old compatible operator is contained in the greatest relation.
    Conversely any one surviving cell generates such an operator. -/
theorem compatible_cell :
    Recurrent compactPoint negPoint po X U ↔
      X≠po ∧ ∃ d : Pt F → Pt F, CycleForms.Compatible d ∧ U=d X := by
  constructor
  · intro r
    obtain ⟨nx,a,sq,sk,e⟩ := recurrent_read.mp r
    exact ⟨nx,sm a,(exact_iff _).mpr ⟨a,sq,sk,fun _ => rfl⟩,e⟩
  rintro ⟨nx,d,h,rfl⟩
  obtain ⟨a,sq,sk,all⟩ := (exact_iff d).mp h
  exact recurrent_read.mpr ⟨nx,a,sq,sk,all X⟩

/-- Existence is exactly the previous solution membership condition
    on every radial fixed state. -/
theorem return_in_states (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    let Q := Links K
    (∃ X U : Pt F, Recurrent compactPoint negPoint po X U) ↔
      ∃ x z y u a, (∀ S, Range.Fixed K S → S x ∧ S z ∧ S y ∧ S u ∧ S a) ∧
        ¬ NativeIncidencePlane.Origin Q x ∧ Cycle.Exchange Q pe pf x z ∧
        Cycle.Plane Q pe pf po x y ∧ Cycle.Plane Q pe pf po y u ∧
        K x z a ∧ K y z a ∧ K u z a :=
  (recurrent_iff_reply F).trans ((unit_reply F).trans
    (RayCycle.fixed_states (ReflectionExamples.model_frame F).1).symm)

#print axioms contraction_test
#print axioms compatible_cell
#print axioms return_in_states
end Concise.FieldModel.SectionGlue
