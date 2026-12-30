import RHInwardEvery
import RHIncidenceValue
import RHIncidenceBlank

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

/-- A comparison with a blank is enough. When k is live, every
    name in its direction which reads as blank at k is blank. -/
theorem inward_visible (w : rw_marked Q e o f M D P)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) :
    ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i := by
  intro k x t z kt kx zero m i xi
  have nk : ¬ Origin Q k := fun h => h t kt
  obtain ⟨_,_,p,h⟩ := rsl_orbit w nk (fun z => z i xi) (frame_direction.mp kx)
  apply cancel_diagonal w.1 zero point x xi
  apply (spin_quiet w.1).mpr
  intro j xj hit
  have jk := ((repeat_paired.mpr p).1.2.2 h j).mpr (local_incidence xj)
  obtain ⟨_,_,q,g⟩ := rsl_orbit w nk (fun z => z x (w.1 _ _ hit))
    (frame_direction.mp (local_incidence jk))
  exact zero j (w.1 _ _ (((incidence_read w).mpr m _ _ (repeat_paired.mpr q) j j g g).mp
    (w.1 _ _ hit)))

/-- Recognition of arbitrary points follows from the diagonal case
    of blank detection. No field or recovered geometry occurs here. -/
theorem inward_point (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  apply (self_point_iff zero).mpr
  intro k silent t kt
  refine detect k k t o kt (.inl (fun _ => Iff.rfl)) zero ?_ t kt
  intro a i j _ ki _
  exact ⟨fun h => (silent i ((ki.1 k).mp (.inl (fun _ => Iff.rfl))) (sym _ _ h)).elim,
    fun h => (zero j (sym _ _ h)).elim⟩

/-- For any self-contacting point, an unreachable live name in its
    direction would give the same comparison as a blank. -/
theorem inward_access (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (axis : ∀ x, Contact.A Q e x → PathAxis Q e x)
    (zero : Origin Q o) (ff : Q f f)
    (detect : ∀ k x t o, Q k t → Contact.A Q k x → (∀ i, ¬ Q o i) →
      PathMatch Q e k x k o → ∀ i, ¬ Q x i) :
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ¬ ¬ ∃ H G, sc_pair Q H G ∧ H f t := by
  intro t ft live miss
  apply live
  apply detect f t f o ff ft zero
  apply (incidence_match sym loop axis).mp
  intro H G h i j fi _
  refine ⟨?_,fun hit => (zero j (sym _ _ hit)).elim⟩
  intro it
  have p := repeat_paired.mp h
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  have bf := (p.2.1.2.2 bt f).mpr (frame_direction.mp ft)
  have fb := ge_touch bf ff (sym _ _ ((p.2.2 fi bt).mpr it))
  obtain ⟨g,fg⟩ := p.2.1.1 f
  obtain ⟨_,s,sat⟩ := ge_saturate (sc_swap sym p)
  exact (miss ⟨_,_,s,sat _ _ _ fg (rw_pair_congr (sc_swap sym p) fg bt fb)⟩).elim

#print axioms inward_visible
#print axioms inward_point
#print axioms inward_access
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
