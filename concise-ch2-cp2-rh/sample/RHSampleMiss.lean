import RHSampleUnit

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


/-- A nonblank representative forces every live member of its
    direction to have exactly the same direction tests. -/
theorem sample_line (sym : ∀ x y, Q x y → Q y x)
    (back : ReturnedCell Q y x v) (vk : Q v k) (yk : Contact.A Q y k)
    (yi : Q y i) (kt : Q k t) (j : X) :
    Contact.A Q k j ↔ Contact.A Q y j := by
  obtain ⟨_,_,_,_,ka,av⟩ := exact_twice sym back vk yk kt
  obtain ⟨_,_,_,_,yb,bv⟩ := exact_twice sym back vk (.inl am_refl) yi
  have h := ((ka.1 j).trans (av.1 j)).trans ((yb.1 j).trans (bv.1 j)).symm
  exact ⟨fun g => local_incidence (h.mp (local_incidence g)),
    fun g => local_incidence (h.mpr (local_incidence g))⟩

/-- A missed entry at a displaced reference can supply a positive
    entry at the old one. No general normalization is used. -/
theorem sample_positive (sym : ∀ x y, Q x y → Q y x)
    (xt : Q x t) (tx : Contact.A Q x t) (miss : ¬ Q x x)
    (neg : ∀ k i w, Q k i → ¬ Q k w → ∃ v, ReturnedCell Q k w v)
    (ki : Q k i) : ∃ v, ReturnedCell Q k i v := by
  obtain ⟨b,base⟩ := neg x t x xt miss
  obtain ⟨y,s,ky,ys,no⟩ := sample_shift sym xt tx miss base ki
  obtain ⟨v,h⟩ := neg y s i ys no
  have yk := local_incidence ky
  have vk := (h.1 k yk).mp (sym _ _ ki)
  have dir := sample_line sym h vk yk ys ki
  refine ⟨v,fun j kj => h.1 j ((dir j).mp kj),⟨fun _ => vk,fun _ => ki⟩,.inr ?_⟩
  intro z j kz zj
  exact (h.2.2.resolve_left (fun blank => blank k vk)) z j ((dir z).mp kz) zj

/-- An alternative test. Only negative entries need a full return.
    Ask for an internal contact at one missing diagonal and for the
    explicit split, so this proof needs no excluded middle. -/
theorem sample_missed :
    ((∃ x y, Q x y ∧ ¬ Q x x) ∧ (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v)) ↔
    (∃ x t, Q x t ∧ Contact.A Q x t ∧ ¬ Q x x) ∧
    (∀ k i x, Q k i → (Q k x ∧ Q x k) ∨ (¬ Q k x ∧ ∃ v, ReturnedCell Q k x v)) := by
  constructor
  · rintro ⟨⟨x,y,xy,miss⟩,cells⟩
    obtain ⟨r,_,_⟩ := (exact_cells xy).mp cells
    obtain ⟨sym,p⟩ := echo_contact.mpr r
    obtain ⟨t,xt,dir,_⟩ := normalize_target sym p xy
    refine ⟨⟨x,t,xt,(dir x).mp (.inl am_refl),miss⟩,?_⟩
    intro k i w ki
    obtain ⟨v,h⟩ := cells k i w ki
    obtain ⟨u,ku,d,_⟩ := normalize_target sym p ki
    have uv := local_incidence ((d v).mp (local_incidence (exact_axis sym ki h)))
    rcases uv with same|off
    · have kw := h.2.1.mpr ((same k).mpr (sym _ _ ku))
      exact .inl ⟨kw,sym _ _ kw⟩
    exact .inr ⟨fun kw => off ⟨k,sym _ _ ku,h.2.1.mp kw⟩,v,h⟩
  rintro ⟨⟨x,t,xt,tx,miss⟩,casesQ⟩
  have sym (k i : X) (ki : Q k i) := ((casesQ k i i ki).resolve_right (fun h => h.1 ki)).2
  have neg (k i w : X) (ki : Q k i) (no : ¬ Q k w) :=
    ((casesQ k i w ki).resolve_left (fun h => no h.1)).2
  refine ⟨⟨x,t,xt,miss⟩,?_⟩
  intro k i w ki
  rcases casesQ k i w ki with ⟨kw,_⟩|⟨_,h⟩
  · exact sample_positive sym xt tx miss neg kw
  exact h

#print axioms sample_line
#print axioms sample_positive
#print axioms sample_missed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
