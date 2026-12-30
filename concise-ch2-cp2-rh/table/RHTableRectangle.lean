import RHTableShift


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- Necessity only. In a solution the two opposite edges are realized by
    the same slide. At either end the two readings determine the output row. -/
theorem table_rectangle (sol : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  obtain ⟨cells,fixed,quiet,_⟩ := finish_necessary sol
  obtain ⟨sym,ee,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  have whole := (self_return_iff.mp cells).2.2
  have norm := (normalize_criterion.mp sol).2.2.1
  obtain ⟨_,_,_,s⟩ := sol
  obtain ⟨_,_,run,_,R,_,f,_,tr,fe,ej,jj,off,both,⟨_,_,m,fy,ye⟩,_⟩ := contact_directions s ee
  obtain ⟨rot,o,T,zero,slide,oe,cover⟩ := early_prepare sym ee whole tr fe ej jj off both m fy ye
  have ff := (rot.1.edge fe fe).mpr ee
  have probe (k x : X) : (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t := by
    rcases resolve k x with h|⟨_,z,h⟩
    · exact .inl h
    exact .inr (fun i ki xi => z i ((h i ki).mp xi))
  have unlit (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    off f e fe b (local_incidence fb) (sym _ _ eb)
  have perp := silence_perp (echo_contact.mp ⟨sym,norm⟩) zero ee ff unlit probe both
  intro l i li miss d k t p a q x y de ke tp aq xy ta pq dt da
  have line := echo_line sym norm ff ((perp l).2.mpr miss) li
  have convertLine {u v : X} (h : Contact.Agree Q l u v) : Contact.Agree Q f u v :=
    fun b fb => h b ((line b).mp fb)
  obtain ⟨M,n,h⟩ := table_move sym ee whole zero slide oe both (convertLine tp)
  obtain ⟨w,aw⟩ := n.toParallel.total a
  have pw := table_agree sym n ee h aw ta
  have af := (frame_directional sym).mpr (n.along aw)
  have wq := both w q (fun b eb => (pw b eb).symm.trans (pq b eb))
    (fun b fb => (af b fb).symm.trans (convertLine aq b fb))
  obtain ⟨z,xz⟩ := n.toParallel.total x
  have tag := finish_tag cells quiet
  have axis := local_polar sym ee whole rot fe both
  have left := table_carry sym ee whole tag axis n de ee h xz dt
  have right := table_carry sym ee whole tag axis (axis_slide_sat n) de ke
    (show ∃ j, M a j ∧ SameRow Q j q from ⟨w,aw,wq⟩)
    (show ∃ j, M x j ∧ SameRow Q j z from ⟨z,xz,am_refl⟩) da
  have xf := (frame_directional sym).mpr (n.along xz)
  have zf : Contact.Agree Q f z y :=
    fun b fb => (xf b fb).symm.trans (convertLine xy b fb)
  have update {u b : X} (be : Q b e) (old : Contact.Match Q d u b z)
      (new : Contact.Match Q d u b y) : Contact.Row Q z y := by
    have eq := (reread_agree sym (reread_orbit cells quiet) b e z y be).mp
      (raw_chain (raw_flip old) new)
    exact early_separate_f sym ee zero rot fe run cover slide oe be
      ((frame_directional sym).mp zf) ((frame_directional sym).mp eq)
  have rename {u b : X} (old : Contact.Match Q d u b z) (row : Contact.Row Q z y) :
      Contact.Match Q d u b y :=
    fun H G pair i j di bj => (old H G pair i j di bj).trans
      ⟨fun jz => sym _ _ ((row j).mp (sym _ _ jz)),fun jy => sym _ _ ((row j).mpr (sym _ _ jy))⟩
  exact ⟨fun h => rename right (update ee left h),fun h => rename left (update ke right h)⟩

theorem table_necessary (s : Q e e ∧ ∃ K L, rax_solution Q e K L) :
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y) := by
  obtain ⟨cells,fixed,quiet,order,split,eq,_⟩ := finish_necessary s
  obtain ⟨sym,_,_,resolve,_⟩ := reread_recover ⟨cells,fixed,quiet⟩
  obtain ⟨o,z⟩ := single_blank split resolve eq
  refine ⟨table_return.mpr ⟨cells,fixed,quiet,order⟩,?_,table_rectangle s⟩
  intro x y
  obtain ⟨k,i,ki,g⟩ := eq x y
  exact ⟨k,i,o,ki,fun ko => z k (sym _ _ ko),g⟩

#print axioms table_rectangle
#print axioms table_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
