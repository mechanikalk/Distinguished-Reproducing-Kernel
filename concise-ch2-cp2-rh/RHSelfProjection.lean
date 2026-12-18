import RHSelfCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Re-evaluate a contact after projecting the first argument onto
    the direction of the second. Checking a successful contact suffices.
    No unit, blank, symmetry or movement is used here. -/
theorem self_contact_iff :
    (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) ↔
    ∀ x k, Q x k → ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a :=
  ⟨fun h x k hit => ((h x k).mp hit).imp (fun _ a => ⟨a.1,a.2.1⟩),
   fun h x k => ⟨fun hit => (h x k hit).imp (fun _ a => ⟨a.1,a.2,
     (a.2 k (.inl (fun _ => Iff.rfl))).mp hit⟩),
     fun ⟨_,_,same,q⟩ => (same k (.inl (fun _ => Iff.rfl))).mpr q⟩⟩

/-- If every original contact survives that evaluation, then the
    reference is recognizable from its own direction. No blank is needed. -/
theorem self_identify (sym : ∀ x y, Q x y → Q y x)
    (equal : ∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨r|apart,same⟩
  · exact r
  have zero : Origin Q k := by
    intro t kt
    obtain ⟨a,ka,_,ak⟩ := (equal t k).mp (sym _ _ kt)
    have hit := sym _ _ ak
    exact apart ⟨a,hit,(same a ka).mpr hit⟩
  exact fun t => same t (.inr fun ⟨a,ka,_⟩ => zero a ka)

/-- In a solved geometry every reading has a representative on the
    direction being read. This includes the entire blank direction. -/
theorem self_project (h : DirectionTests Q e) :
    ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨o,_,_,_,_,w⟩ := contact_chart h
  have zero := ra_origin w
  have point := (self_point_iff zero).mp (self_point h)
  intro k x
  rcases ag_classify w k with z|⟨a,ka⟩
  · exact ⟨x,.inr (fun ⟨t,kt,_⟩ => z t kt),fun _ _ => Iff.rfl⟩
  have nk : ¬ Origin Q k := fun b => b a ka
  rcases rsl_test w nk x with ⟨t,kt,xt⟩|miss
  · have nt : ¬ Origin Q t := fun z => z x (w.1 _ _ xt)
    obtain ⟨b,tb,hit⟩ := (rsl_test w nt t).resolve_right (fun silent =>
      nt (point t (fun u tu hit => by
        obtain ⟨v,tv,row⟩ := frame_direction.mp tu
        exact silent v tv ((rw_column w.1 row).mpr hit))))
    have eq := (af_change w nk nt (rw_align kt) x b).mp
      (rb_shift_meet w.1 xt (w.1 _ _ hit))
    have dir := (calibration_axis w).mpr (frame_direction.mpr (rw_align kt))
    have line : Contact.A Q k b := (calibration_axis w).mp (by
      rcases (calibration_axis w).mpr (frame_direction.mpr (rw_align tb)) with full|incl
      · exact .inl full
      exact .inr fun u v agree => incl u v ((dir.resolve_left
        (fun full => nt ((calibration_full w).mp full))) u v agree))
    exact ⟨b,line,(frame_directional w.1).mpr eq⟩
  exact ⟨o,.inr (fun ⟨t,_,ot⟩ => zero t ot),(frame_directional w.1).mpr
    (fun t kt => ⟨fun h => (miss t kt h).elim,fun h => (zero t h).elim⟩)⟩

/-- With the remaining comparisons fixed, the single equality on
    contacts characterizes exactly the earlier solutions at the mark. -/
theorem self_projection_iff (rest : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x k, Q x k ↔ ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧ Q a k) := by
  constructor
  · intro s
    have project := self_project (contact_direction_iff.mpr s)
    exact self_contact_iff.mpr (fun x k _ => project k x)
  intro equal
  have point := self_identify (self_return_iff.mp rest.1).1 equal
  exact self_criterion.mpr ⟨rest.1,point,rest.2⟩

#print axioms self_contact_iff
#print axioms self_identify
#print axioms self_project
#print axioms self_projection_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
