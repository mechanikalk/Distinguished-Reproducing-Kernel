import RHNormalizeCriterion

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

/-- In a symmetric table where every pair of live rows shares
    a contact, paths cannot move a live row. -/
theorem normalize_dense_path
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t)
    (h : ContactPath Q e a x u) : Contact.Row Q x u := by
  rcases h.2 with ⟨zx,zu⟩|⟨_,_,_,_,i,j,_,xi,_,_,uj⟩
  · exact fun t => ⟨fun h => (zx t h).elim,fun h => (zu t h).elim⟩
  obtain ⟨_,xt,ut⟩ := meet _ _ _ _ xi uj
  exact ge_touch (frame_direction.mp ((h.1 x).mp (.inl (fun _ => Iff.rfl)))) xt ut

/-- The full unmarked rule holds if all live points have a
    self-contact and every two live rows intersect. -/
theorem normalize_dense (sym : ∀ x y, Q x y → Q y x)
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t)
    (split : ∀ x, Origin Q x ∨ Q x x) : Normalizes Q := by
  rintro k x kx ⟨t,kt⟩ ⟨s,xs⟩
  have kk := (split k).resolve_left (fun z => z t kt)
  have cover (y : X) : ContactPath Q k k y y := by
    refine ⟨fun _ => Iff.rfl,?_⟩
    rcases split y with z|yy
    · exact .inl ⟨z,z⟩
    have p := repeat_paired.mpr (sc_refl Q)
    exact .inr ⟨k,k,incidence_share p rfl rfl ⟨k,kk,kk⟩,incidence_share p rfl rfl
      (meet k y k y kk yy)⟩
  obtain ⟨_,ki,xi⟩ := meet _ _ _ _ kt xs
  have pair := incidence_return.mpr
    (incidence_pair sym cover (repeat_paired.mpr (sc_refl Q)) rfl rfl)
  exact ⟨k,k,.inl (fun _ => Iff.rfl),kk,shared_forget
    ⟨pair.1,fun l m n j h g => (pair.2.2 l m n j h g).mp⟩,
    inward_name (cover x) (ge_touch (frame_direction.mp (local_incidence kx)) xi ki)⟩

/-- Such a table admits no solution at any mark. The additive
    opposite would have both the same and a different row. -/
theorem normalize_exclude
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t) :
    ¬ ∃ i K L, rax_solution Q i K L := by
  rintro ⟨e,K,L,s⟩
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨a,live⟩ := an_axis w en
  obtain ⟨i,ei⟩ := (ag_classify w e).resolve_left (fun z => am_one_live w ((am_is_zero w).mp z))
  obtain ⟨j,nj⟩ := (ag_classify w n).resolve_left (fun z => live ((am_is_zero w).mp z))
  obtain ⟨_,et,nt⟩ := meet e n i j ei nj
  exact an_distinct w en (ge_touch a et nt)

/-- For a live reference, a single test reads its whole direction. -/
theorem normalize_read (sym : ∀ x y, Q x y → Q y x)
    (meet : ∀ x y i j, Q x i → Q y j → ∃ t, Q x t ∧ Q y t)
    (kk : Q k k) (eq : Q x k ↔ Q y k) : Contact.Agree Q k x y := by
  intro t kt
  have row {z : X} (zt : Q z t) : Contact.Row Q k t := by
    obtain ⟨_,ku,tu⟩ := meet _ _ _ _ kk (sym _ _ zt)
    exact ge_touch (frame_direction.mp kt) ku tu
  exact ⟨fun h => (rw_column sym (row h)).mp (eq.mp ((rw_column sym (row h)).mpr h)),
    fun h => (rw_column sym (row h)).mp (eq.mpr ((rw_column sym (row h)).mpr h))⟩

#print axioms normalize_dense_path
#print axioms normalize_dense
#print axioms normalize_exclude
#print axioms normalize_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
