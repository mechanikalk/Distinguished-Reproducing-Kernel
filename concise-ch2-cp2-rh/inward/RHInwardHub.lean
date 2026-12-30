import RHInwardCriterion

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- When every live point contacts itself, a hub rules out a solution at any
    unit. At the hub any perpendicular output would be blank. The
    blank diagram forces that same output to make a contact. -/
theorem inward_hub (all : ∀ x y, Q x y → Q x d)
    (split : ∀ x, Origin Q x ∨ Q x x) :
    ¬ ∃ e K L, rax_solution Q e K L := by
  rintro ⟨e,_,_,s⟩
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have loop := (split e).resolve_left (fun z => am_one_live w ((am_is_zero w).mp z))
  obtain ⟨sym,_,reach,detect,f,ff,each,_⟩ := inward_criterion.mp ⟨loop,_,_,s⟩
  have axis := (inward_axis sym loop).mp reach
  obtain ⟨_,_,step,_⟩ := each o
  obtain ⟨v,ve,fv⟩ := inward_middle sym loop ff axis detect (ra_origin w) step
  obtain ⟨_,u,_,du⟩ := each d
  have p := (incidence_turn sym loop axis).mpr du
  have fd := all f f ff
  have uv := (p.2 f v ff ve fv Eq Eq (repeat_paired.mpr (sc_refl Q)) u f rfl rfl).mpr fd
  exact du.1 d (.inl (fun _ => Iff.rfl)) (all _ _ uv)

/-- In a relation with a hub, each live direction consists only
    of the names of one row and the blanks. -/
theorem inward_hub_tests (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : ∀ x y, Q x y → Q x d)
    (split : ∀ x, Origin Q x ∨ Q x x) :
    (∀ x, ContactPath Q e e x x) ∧
    (∀ x, Contact.A Q e x → ReachesUnit Q e x) ∧
    (∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) ∧
    ∀ x y u v, PathMatch Q e x y u v ↔ (Q x y ↔ Q u v) := by
  have self (x : X) : ContactPath Q e e x x := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    rcases split x with z|xx
    · exact .inl ⟨z,z⟩
    have ed := all e e loop
    exact .inr ⟨e,e,⟨.inl (fun _ => Iff.rfl),e,e,loop,loop,.inl (fun _ => Iff.rfl),loop,loop⟩,
      .inl (fun _ => Iff.rfl),d,d,ed,all x x xx,.inl (fun _ => Iff.rfl),ed,all x x xx⟩
  have fixed {x y a : X} (h : ContactPath Q e a x y) : Contact.Row Q x y := by
    rcases h.2 with ⟨zx,zy⟩|⟨_,_,_,_,t,s,_,xt,_,_,ys⟩
    · exact fun t => ⟨fun hit => (zx t hit).elim,fun hit => (zy t hit).elim⟩
    exact ge_touch (frame_direction.mp ((h.1 x).mp (.inl (fun _ => Iff.rfl))))
      (all _ _ xt) (all _ _ ys)
  have eq (x y u v : X) : PathMatch Q e x y u v ↔ (Q x y ↔ Q u v) :=
    ⟨fun h => h e x u (self e) (self x) (self u),
      fun h _ _ _ _ a b => (fixed a y).symm.trans (h.trans (fixed b v))⟩
  refine ⟨self,?_,?_,eq⟩
  · intro x ex
    rcases split x with z|xx
    · exact .inl z
    have xe := ge_touch (frame_direction.mp (local_incidence ex)) (all _ _ xx) (all _ _ loop)
    have p := incidence_return.mpr
      (incidence_pair sym self (repeat_paired.mpr (sc_refl Q)) rfl rfl)
    exact .inr ⟨e,e,x,⟨p.1,fun i j u v a b => (p.2.2 i j u v a b).mp⟩,
      self x,inward_name (self x) xe⟩
  intro k x t o kt kx z m i xi
  have row := ge_touch (frame_direction.mp kx) (all _ _ kt) (all _ _ xi)
  have kk := (split k).resolve_left (fun h => h t kt)
  exact z k (sym _ _ (((eq _ _ _ _).mp m).mp (sym _ _ ((row k).mp kk))))

#print axioms inward_hub
#print axioms inward_hub_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
