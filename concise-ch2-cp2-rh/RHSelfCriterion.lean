import RHSelfRecovery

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


/-- Every solved table gives each point back from its own direction,
    including points outside the unit column. -/
theorem self_point (h : DirectionTests Q e) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  have whole := raw_complete h
  apply (self_point_iff (ra_origin w)).mpr
  intro k silent
  obtain ⟨a,r⟩ := ((raw_whole h.1 h.2.1).mp whole).2 k k
  rcases r.2.2 with blank|⟨_,_,i,p,ki,ik⟩
  · exact (raw_diagonal h r).mp blank
  exact (silent i ((p.1.2.2 ki k).mp (.inl (fun _ => Iff.rfl))) (h.1 _ _ ik)).elim

/-- Only the old forward change and separation are used to verify this
    local test. In particular the proof works on the comparison plane. -/
theorem self_compatibility (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) (move : ∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) :
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  obtain ⟨_,_,m,fy,ye⟩ := move
  have step := local_step_of_motion sym loop whole rot fe both m fy ye
  intro k x a u v ke _ xa xu av
  exact (frame_directional sym).mpr
    (step.2.1 (fun z => z e ke) xu av ((frame_directional sym).mp xa))

/-- Both implications use the same relation and the same mark.
    The right side contains no prescribed cycle or number of directions. -/
theorem self_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v := by
  refine ⟨?_,fun h => contact_direction_iff.mp (self_recover h)⟩
  intro sol
  have h := contact_direction_iff.mpr sol
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart h
  obtain ⟨sym,loop,whole,R,S,f,_,tr,fe,ej,jj,quiet,both,move,_⟩ := raw_criterion.mp h
  have off : ¬ ∀ t, Contact.A Q e t := fun all => quiet f e fe e (all f) loop
  have rot := contact_perp sym loop off h.2.2.1 tr ej jj quiet
  exact ⟨self_return_iff.mpr ⟨sym,loop,whole⟩,self_point h,(self_witness w).2,
    R,f,rot,fe,self_compatibility sym loop whole rot fe both move⟩

/-- Even testing the point law and the positive witness condition
    does not require adding a separate equality of directions. -/
theorem self_restored (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∀ k x, Contact.A Q k x ↔ CalAxis (Contact.Agree Q) k x) ∧
    ∀ k x y, Contact.A Q k x → Contact.A Q k y →
      (Contact.Agree Q k x y ↔ Contact.Row Q x y) := by
  obtain ⟨_,_,_,_,_,w⟩ := contact_chart (self_recover h)
  have back := (self_witness w).1
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp h.1
  obtain ⟨_,_,rot,fe,_⟩ := h.2.2.2
  have off : ¬ ∀ t, Contact.A Q e t :=
    fun all => rot.2 _ _ fe _ (frame_direction.mp (all _)) loop
  have full := fun x => (self_full (x := x) sym loop
    ((raw_whole sym loop).mp whole).1 off back).mp
  exact ⟨back,(self_direction_iff back full).mp h.2.1⟩

#print axioms self_point
#print axioms self_compatibility
#print axioms self_criterion
#print axioms self_restored
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
