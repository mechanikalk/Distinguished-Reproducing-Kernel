import RHBasisSumRational
import RHIndexExchange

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
variable {I J : X → Prop} {H G : (X → X → Prop) → X → Prop} {A B : X → X → Prop}

/-- A relational sum can replace each chosen summand by a row-equivalent
    one, retaining exactly the same representative of its final value. -/
theorem basis_sum_map (w : rw_marked Q e o f M D P)
    (s : IndexSum Q o I H) (x : H A a)
    (map : ∀ i u, I i → A i u → ∃ v, B i v ∧ SameRow Q u v) :
    H B a := by
  refine s (fun S F => (∀ i u, S i → A i u → ∃ v, B i v ∧ SameRow Q u v) →
    ∀ b, F A b → F B b) (fun _ _ h => h) ?_ map a x
  rintro S F i ih _ all b ⟨u,v,hu,hv,uv⟩
  obtain ⟨z,hz,vz⟩ := all i v (.inr rfl) hv
  exact ⟨u,z,ih (fun j r hj => all j r (.inl hj)) u hu,hz,
    (ag_rows w am_refl vz am_refl).mp uv⟩

/-- Insert one actual value at an occupied position and zero elsewhere.
    The entries need neither decidable equality nor canonical names. -/
theorem basis_sum_spike (w : rw_marked Q e o f M D P) (s : IndexSum Q o I H)
    (hi : I i) (entry : A i a) :
    H (fun j x => (i = j ∧ A i x) ∨ (i ≠ j ∧ x = o)) a := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w) a
  refine s (fun S F => IndexSum Q o S F ∧
    (S i → F (fun j x => (i = j ∧ A i x) ∨ (i ≠ j ∧ x = o)) a))
    ⟨index_empty,fun no => no.elim⟩ ?_ |>.2 <| hi
  intro S F k ih fresh
  refine ⟨index_next ih.1 fresh,?_⟩
  intro mem
  rcases mem with old|eq
  · exact ⟨a,o,ih.2 old,.inr ⟨fun ik => fresh (ik ▸ old),rfl⟩,zero.2⟩
  subst k
  refine ⟨o,a,?_,.inl ⟨rfl,entry⟩,zero.1⟩
  exact index_map ih.1 (index_zero w ih.1)
    (fun j _ hj eq => .inr ⟨fun ij => fresh (ij.symm ▸ hj),eq⟩)

/-- A column of the diagonal array returns a representative of the
    original entry even when that entry has several possible values. -/
theorem basis_sum_extract (w : rw_marked Q e o f M D P) (s : IndexSum Q o I H)
    (hj : I j) (col : H (fun i x => (i = j ∧ A i x) ∨ (i ≠ j ∧ x = o)) a) :
    ∃ b, A j b ∧ SameRow Q a b := by
  let U := fun i x => (i = j ∧ A i x) ∨ (i ≠ j ∧ x = o)
  refine (s (fun S F => IndexSum Q o S F ∧
    (S j → ∀ x, F U x → ∃ b, A j b ∧ SameRow Q x b))
    ⟨index_empty,fun no => no.elim⟩ ?_).2 hj a col
  intro S F k ih fresh
  refine ⟨index_next ih.1 fresh,?_⟩
  rintro mem x ⟨u,v,hu,hv,uv⟩
  rcases mem with old|eq
  · obtain ⟨b,hb,ub⟩ := ih.2 old u hu
    have vo := (hv.resolve_left (fun h => fresh (h.1.symm ▸ old))).2
    subst v
    exact ⟨b,hb,am_trans (am_rev ((rc_add_zero w am_refl).mp uv)) ub⟩
  subst k
  have jv := (hv.resolve_right (fun h => h.1 rfl)).2
  have zero : F (fun _ x => x = o) u := by
    refine index_map ih.1 hu ?_
    intro i y hi cell
    exact (cell.resolve_left (fun h => fresh (h.1 ▸ hi))).2
  have uo := index_single (u':=fun _ x => x = o) w ih.1 (fun _ _ _ _ hy hz => by
    cases hy
    cases hz
    exact am_refl) zero (index_zero w ih.1)
  exact ⟨v,jv,am_rev ((rc_add_zero w uo).mp (an_swap w uv))⟩

/-- Exchange the rows and columns of a diagonal array of witnesses.
    Every enumeration of the same finite set admits exactly the same
    totals, even when the relation of summands is multivalued. -/
theorem basis_sum_same (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : IndexSum Q o I H) (t : IndexSum Q o J G) (eq : ∀ i, I i ↔ J i)
    (x : H A a) : G A a := by
  let U := fun i j x => (i = j ∧ A i x) ∨ (i ≠ j ∧ x = o)
  have rows : H (fun i => G (U i)) a :=
    index_map s x (fun i _ hi ai => basis_sum_spike w t ((eq i).mp hi) ai)
  have cols := index_exchange_forward (U:=U) w pin s t rows
  exact basis_sum_map w t cols (fun j _ hj col =>
    basis_sum_extract (A:=A) w s ((eq j).mpr hj) col)

#print axioms basis_sum_map
#print axioms basis_sum_spike
#print axioms basis_sum_extract
#print axioms basis_sum_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
