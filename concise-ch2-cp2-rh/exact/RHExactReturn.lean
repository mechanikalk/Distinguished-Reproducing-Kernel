import RHExactOrder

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


/-- The exchange law upgrades the return of shared contacts to
    equality of all comparisons on every column. -/
theorem exact_upgrade (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (comm : hs_pair_order Q) (aj : Q a j) (shared : KeepsShared Q a v) :
    ExactChange Q a v := by
  have q := repeat_paired.mp (echo_pair sym p aj shared)
  have cover := echo_cover sym p aj
  have extend (b : X) (ab : ContactPath Q a b a b) : ∃ c, PathReturn Q a b c := by
    have hit : ∃ i, Q b i := by
      rcases ab.2 with ⟨z,_⟩|⟨_,_,⟨_,_,s,_,_,_,bs,_⟩,_⟩
      · exact (z j aj).elim
      exact ⟨s,bs⟩
    obtain ⟨i,bi⟩ := hit
    obtain ⟨_,_,pair,h⟩ := echo_move sym p aj ((ab.1 a).mp (.inl am_refl)) bi
    obtain ⟨c,ac⟩ := pair.2.1.1 a
    exact ⟨c,incidence_return.mpr (incidence_pair sym cover (repeat_paired.mpr pair) h ac)⟩
  refine ⟨shared.1,?_⟩
  intro t
  obtain ⟨s,ts⟩ := q.2.1.1 t
  refine ⟨s,fun k => ((repeat_paired.mpr q).2.1.2.2 ts k).mp,?_⟩
  intro x u xu
  apply (incidence_compare cover extend).mp
  intro H G test i l xi ul
  obtain ⟨m,im⟩ := shared.1 i
  have lm := comm q (repeat_paired.mp test) xu ul xi im
  exact (q.2.2 im ts).trans (lm s).symm

/-- Every representative on a live direction is reachable, even
    for a cell whose value is not a contact. -/
theorem exact_restore (sym : ∀ x y, Q x y → Q y x) (p : Normalizes Q)
    (comm : hs_pair_order Q) (kt : Q k t)
    (kv : Contact.A Q k v) (read : Contact.Agree Q k x v) : ReturnedCell Q k x v := by
  have hit : Q k x ↔ Q v k := (Iff.intro (sym k x) (sym x k)).trans (read k (.inl am_refl))
  refine ⟨read,hit,?_⟩
  rcases echo_cases sym p kt v with blank|⟨s,vs⟩
  · exact .inl blank
  right
  intro y i ky yi
  obtain ⟨a,shared,ya,av⟩ := echo_path sym p vs ((echo_line sym p kt kv vs y).mp ky) yi
  have live : ∃ j, Q a j := by
    rcases ya.2 with ⟨z,_⟩|⟨_,_,⟨_,j,_,aj,_⟩,_⟩
    · exact (z i yi).elim
    exact ⟨j,aj⟩
  obtain ⟨j,aj⟩ := live
  exact ⟨a,(av.1 a).mp (.inl am_refl),ya,exact_upgrade sym p comm aj shared⟩

/-- Exact return of positive entries alone is precisely the old
    contact equation together with exchange, including empty tables. -/
theorem exact_positive :
    (∀ k x, Q k x → ∃ v, ReturnedCell Q k x v) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q := by
  refine ⟨fun r => ⟨exact_echo r,exact_order r⟩,?_⟩
  rintro ⟨r,comm⟩ k x kx
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨v,_,kv,read,_⟩ := echo_row sym p kx
  exact ⟨v,exact_restore sym p comm kx kv ((read x).mp kx)⟩

/-- A live row suffices to extract projection also at blank
    references. A blank sees every point in its direction. -/
theorem exact_cells (ij : Q i j) :
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ↔
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) := by
  constructor
  · intro h
    obtain ⟨r,comm⟩ := exact_positive.mp (fun k x kx => h k x x kx)
    obtain ⟨sym,p⟩ := echo_contact.mpr r
    refine ⟨r,comm,?_⟩
    intro k x
    rcases echo_cases sym p ij k with z|⟨t,kt⟩
    · exact ⟨x,.inr (fun ⟨t,kt,_⟩ => z t kt),fun _ _ => Iff.rfl⟩
    obtain ⟨v,back⟩ := h k t x kt
    exact ⟨v,exact_axis sym kt back,back.1⟩
  rintro ⟨r,comm,project⟩ k t x kt
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨v,kv,read⟩ := project k x
  exact ⟨v,exact_restore sym p comm kt kv read⟩

#print axioms exact_upgrade
#print axioms exact_restore
#print axioms exact_positive
#print axioms exact_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
