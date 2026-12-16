import SignedFace
import CoordLiteral

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

open Concise.ContactInput (edgeReturn)

/-- A complete test from the compact input. The proposed second
    table is only compared with the output of the single-table rule. -/
theorem hs_from_compact :
    rax_solution Q e K L ↔ hs_face K ∧ hs_unit K e ∧ ¬ Links K e e ∧
      (∀ x y z, L x y z ↔ hs_mate K x y z) ∧ (Equivalent Q (Links K) ∨ Equivalent Q (Links L)) := by
  constructor
  · intro s
    exact ⟨(hs_face_of s).1,(hs_common_unit s).1.mpr am_refl,(hs_face_order s).1,
      fun x y z => ((hs_mates s).1 x y z).symm,(hs_input_faces s).mp s⟩
  rintro ⟨h,u,off,g,d⟩
  rcases hs_face_at h u with ⟨_,s⟩|⟨on,_⟩
  · have r := hs_replace_tables (U := K) s (fun _ _ _ => Iff.rfl) g
    exact (hs_input_faces r).mpr d
  exact (off on).elim

theorem hs_from_partner :
    rax_solution Q e K L ↔ hs_face L ∧ hs_unit L e ∧ Links L e e ∧
      (∀ x y z, K x y z ↔ hs_mate L x y z) ∧ (Equivalent Q (Links K) ∨ Equivalent Q (Links L)) := by
  constructor
  · intro s
    exact ⟨(hs_face_of s).2,(hs_common_unit s).2.mpr am_refl,(hs_face_order s).2,
      fun x y z => ((hs_mates s).2 x y z).symm,(hs_input_faces s).mp s⟩
  rintro ⟨h,u,on,g,d⟩
  rcases hs_face_at h u with ⟨off,_⟩|⟨_,s⟩
  · exact (off on).elim
  have r := hs_replace_tables (V := L) s g (fun _ _ _ => Iff.rfl)
  exact (hs_input_faces r).mpr d

/-- Pointwise agreement of just one input face suffices for
    uniqueness of the other, without common marks or contacts. -/
theorem hs_single_unique {U V : X → X → X → Prop}
    (s : rax_solution Q e K L) (r : rax_solution R i U V) :
    (∀ x y z, K x y z ↔ U x y z) ↔ (∀ x y z, L x y z ↔ V x y z) := by
  constructor
  · intro a
    have g := hs_replace_tables (V := V) r a (fun _ _ _ => Iff.rfl)
    exact fun x y z => ((hs_mates s).1 x y z).symm.trans ((hs_mates g).1 x y z)
  intro b
  have g := hs_replace_tables (U := U) r (fun _ _ _ => Iff.rfl) b
  exact fun x y z => ((hs_mates s).2 x y z).symm.trans ((hs_mates g).2 x y z)

theorem hs_face_input : edgeReturn Q ↔ ∃ K, hs_face K ∧ Equivalent Q (Links K) := by
  constructor
  · intro h
    obtain ⟨e,K,L,s⟩ := rax_input.mp (ce_rows.mp h)
    rcases (hs_input_faces s).mp s with d|d
    · exact ⟨K,(hs_face_of s).1,d⟩
    exact ⟨L,(hs_face_of s).2,d⟩
  rintro ⟨K,h,d⟩
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · exact ce_rows.mpr (rax_input.mpr ⟨i,K,hs_mate K,(hs_input_faces s).mpr (.inl d)⟩)
  exact ce_rows.mpr (rax_input.mpr ⟨i,hs_mate K,K,(hs_input_faces s).mpr (.inr d)⟩)

/-- Any finite sequence of recordings preserves exactly the strength
    of its input, in either order of the original faces. -/
theorem hs_face_chain (h : hs_face K) {Z T : Prop}
    (c : pure_chain K (hs_mate K) Z T) : T ↔ Z := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · exact au_chain_iff (rax_solution_iff.mp s) c
  have rev : pure_chain (hs_mate K) K Z T := fun C z a b => c C z b a
  exact au_chain_iff (rax_solution_iff.mp s) rev

theorem hs_face_record {Z : Prop} (h : hs_face K) :
    pure_record K (pure_record (hs_mate K) Z) ↔ Z :=
  hs_face_chain h (fun _ z a b => a _ (b _ z))

/-- The initial validity sentence can itself be recorded and read. -/
theorem hs_face_self :
    hs_face K ↔ pure_record K (pure_record (hs_mate K) (hs_face K)) :=
  ⟨fun h => (hs_face_record h).mpr h,fun p => pure_record_read (pure_record_read p)⟩

/-- An independent proposition can be added to the record exactly
    when the proposition itself holds. -/
theorem hs_face_strength {Z : Prop} :
    (∃ K, hs_face K ∧ Equivalent Q (Links K) ∧ pure_record K (pure_record (hs_mate K) Z)) ↔
    edgeReturn Q ∧ Z := by
  constructor
  · rintro ⟨K,h,d,p⟩
    exact ⟨hs_face_input.mpr ⟨K,h,d⟩,(hs_face_record h).mp p⟩
  rintro ⟨r,p⟩
  obtain ⟨K,h,d⟩ := hs_face_input.mp r
  exact ⟨K,h,d,(hs_face_record h).mpr p⟩

#print axioms hs_from_compact
#print axioms hs_from_partner
#print axioms hs_single_unique
#print axioms hs_face_input
#print axioms hs_face_chain
#print axioms hs_face_record
#print axioms hs_face_self
#print axioms hs_face_strength
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
