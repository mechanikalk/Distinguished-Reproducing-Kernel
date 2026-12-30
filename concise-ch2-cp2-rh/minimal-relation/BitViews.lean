import BitImage
import BitReading

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q D R : X → X → Prop} {e x y : X}
variable {K L : X → X → X → Prop}

/-- A direct decoder using only binary comparisons. Any admissible
    diagonal cell provides the same reference level. -/
def bit_restore (D : X → X → Prop) (x y : X) : Prop :=
  ∃ e, rw_at D e ∧ ∀ R, SameViews D R → (R y x ↔ R e e)

/-- Flipping the level permutes entire rows and columns within each direction. -/
theorem bit_views (s : rax_solution D e K L) : SameViews D (bit_turn D) := by
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨R,m,_,col⟩ := views_table w.1 (repeat_paired.mpr (an_map w).1)
  apply views_congr m
  intro x y
  apply Iff.trans _ (bit_turn_iff w x y).symm
  obtain ⟨n,yn,ny⟩ := (an_group w).inverse y
  constructor
  · exact fun h => ⟨n,yn,(col n y ny x).mpr h⟩
  rintro ⟨j,yj,xj⟩
  have jn := (an_group w).cancel yj yn am_refl
  exact (col n y ny x).mp (((dc_rows w.1).edge am_refl jn).mp xj)

theorem bit_views_join (a : SameViews Q D) (b : SameViews D R) : SameViews Q R :=
  ⟨fun k p => (a.1 k p).trans (b.1 k p),fun k p => (a.2 k p).trans (b.2 k p)⟩

/-- Full pairing values, including all repeated output names, agree. -/
theorem bit_values (m : SameViews Q D) (e x y a : X) :
    bit_value Q e x y a ↔ bit_value D e x y a :=
  ⟨fun h => ⟨views_axis m h.1,fun _ t => h.2 _ (bit_views_join m t)⟩,
    fun h => ⟨views_axis (views_reverse m) h.1,
      fun _ t => h.2 _ (bit_views_join (views_reverse m) t)⟩⟩

theorem bit_reference (s : rax_solution Q e K L) (ee : Q e e) (x y : X) :
    (∀ R, SameViews Q R → (R y x ↔ R e e)) ↔ Q x y := by
  obtain ⟨_,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,read,unit,contact,_⟩ := bit_read s ee
  constructor
  · intro h
    exact (ap_contact ((read x y e).mp ⟨.inl am_refl,h⟩)).mpr ee
  intro hit R views
  obtain ⟨a,xy,ua⟩ := (contact x y).mpr hit
  have ae : Contact.Row (fun i j => Q j i) a e := fun _ => rw_column w.1 ((unit a).mp ua)
  exact (xy.2 R views).trans (views_equal (views_transpose views) ae e)

/-- Failure of self-contact at one frame rules out every diagonal hit. -/
theorem bit_no_loop (valid : bit_compact D) (x : X) : ¬ D x x := by
  obtain ⟨e,⟨_,_,_,_,_,w⟩,off⟩ := valid
  intro h
  exact off ((ap_contact ((un_level w).mpr (.inl h))).mp h)

/-- At every frame the comparison decoder and the opposite-column decoder
    yield exactly the same contact on the original names. -/
theorem bit_reference_at (valid : bit_compact D) (m : rw_at D e) (x y : X) :
    (∀ R, SameViews D R → (R y x ↔ R e e)) ↔ bit_turn D x y := by
  obtain ⟨K,L,s⟩ := un_support.mp m
  have views := bit_views s
  obtain ⟨t,flip⟩ := bit_exchange s
  apply Iff.trans _ (bit_reference t (flip.mpr (bit_no_loop valid e)) x y)
  exact ⟨fun h _ r => h _ (bit_views_join views r),
    fun h _ r => h _ (bit_views_join (views_reverse views) r)⟩

theorem bit_restore_iff (valid : bit_compact D) : Equivalent (bit_restore D) (bit_turn D) := by
  intro x y
  constructor
  · rintro ⟨_,m,h⟩
    exact (bit_reference_at valid m x y).mp h
  intro h
  obtain ⟨e,m⟩ := (show ∃ e, rw_at D e from valid.imp (fun _ a => a.1))
  exact ⟨e,m,(bit_reference_at valid m x y).mpr h⟩

#print axioms bit_restore
#print axioms bit_views
#print axioms bit_views_join
#print axioms bit_values
#print axioms bit_reference
#print axioms bit_no_loop
#print axioms bit_reference_at
#print axioms bit_restore_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
