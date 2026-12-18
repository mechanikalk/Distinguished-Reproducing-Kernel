import RHBiLaws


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
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- A nonempty, three-column example from the marked geometry itself.
    Use the same enumeration for both signatures. -/
theorem bi_example (w : rw_marked Q e o f M D P) :
    ∃ (I : X × X → Prop), ∃ H, IndexSum Q o I H ∧
      I (e,o) ∧ I (o,e) ∧ I (o,f) ∧
      (∀ i, I i → i = (e,o) ∨ i = (o,e) ∨ i = (o,f)) ∧
      BiIndependent Q e o I (fun i => i) ∧
      ∀ sign, BiLaws Q e o sign I H (fun i => i) := by
  let A := (e,o)
  let B := (o,e)
  let C := (o,f)
  have frm : hs_frame Q e o true A B C := hs_basis_frame w true
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frm
  have ne {U V : X × X} (live : ¬ hs_form Q e o true U U o)
      (off : hs_form Q e o true U V o) : V ≠ U := by
    intro eq
    exact live (eq ▸ off)
  have first := index_next (α:=A) (index_empty (Q:=Q) (o:=o)) (fun h => h)
  have second := index_next (α:=B) first (fun h => ne na ab (h.resolve_left (fun p => p)))
  have last := index_next (α:=C) second (by
    rintro ((bad|ca)|cb)
    · exact bad
    · exact ne na ac ca
    exact ne nb bc cb)
  let S := fun i => ((False ∨ i = A) ∨ i = B) ∨ i = C
  have ha : S A := .inl (.inl (.inr rfl))
  have hb : S B := .inl (.inr rfl)
  have hc : S C := .inr rfl
  have cases3 (i : X × X) (hi : S i) : i = A ∨ i = B ∨ i = C := by
    rcases hi with ((bad|a)|b)|c
    · exact bad.elim
    · exact .inl a
    · exact .inr (.inl b)
    exact .inr (.inr c)
  have ax (i : X × X) (hi : S i) : Aligned Q e i.1 := by
    rcases cases3 i hi with rfl|rfl|rfl
    · exact am_unit
    · exact am_null w
    exact am_null w
  have live (i : X × X) (hi : S i) : ¬ hs_form Q e o true i i o := by
    rcases cases3 i hi with rfl|rfl|rfl
    · exact na
    · exact nb
    exact nc
  have perp (i j : X × X) (hi : S i) (hj : S j) (ji : j ≠ i) : hs_form Q e o true i j o := by
    rcases cases3 i hi with rfl|rfl|rfl <;> rcases cases3 j hj with rfl|rfl|rfl
    · exact (ji rfl).elim
    · exact ab
    · exact ac
    · exact hs_swap w ab am_star_zero
    · exact (ji rfl).elim
    · exact bc
    · exact hs_swap w ac am_star_zero
    · exact hs_swap w bc am_star_zero
    exact (ji rfl).elim
  have ind : BiIndependent Q e o S (fun i => i) := by
    intro i hi dep
    exact live i hi ((packet_perp (Y:=fun i => i) (I:=fun j => S j ∧ j ≠ i)
      (sign:=true) w (ax i hi)).mp (fun j hj => perp i j hi hj.1 hj.2) i dep)
  refine ⟨S,_,last,ha,hb,hc,cases3,ind,?_⟩
  intro sign
  refine bi_laws w last ax ?_ ind
  rintro U ⟨nz,_,rad⟩
  exact nz (hs_frame_zero w (hs_basis_frame w sign)
    (rad A (bi_col ha)) (rad B (bi_col hb)) (rad C (bi_col hc)))

#print axioms bi_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
