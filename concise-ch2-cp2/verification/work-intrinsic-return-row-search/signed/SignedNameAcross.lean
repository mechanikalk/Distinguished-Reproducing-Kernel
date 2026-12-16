import SignedNameInput
import SignedNameProbes
import UnitFamily
import UnitReturn
import ReturnTurnLinks
import ReturnRowIndex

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
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {Y : Type} {W : Y → Y → Prop} {F : X → Y → Prop} {E : Y}
variable {K' L' : Y → Y → Y → Prop}

/-- Transport preserves every entry of both tables, with the very same
    relation on the two arguments and on the output. -/
theorem hs_name_carry (s : rax_solution Q e K L) (t : rax_solution W E K' L')
    (d : Bridge Q W F) (de : F e E) : ir_carry F K K' ∧ ir_carry F L L' := by
  obtain ⟨_,_,_,_,_,h⟩ := un_carry s t d de
  exact ⟨fun {_ _ _ _ _ _} a b c => (h _ _ _ _ _ _ a b c).2.2.2.1,
    fun {_ _ _ _ _ _} a b c => (h _ _ _ _ _ _ a b c).2.2.2.2⟩

/-- Pull the two tables back along any relation total in both
    directions. Multiple names for a single row are allowed here. -/
theorem hs_name_pull (s : rax_solution (Links K') E K' L')
    (left : ∀ x, ∃ a, F x a) (right : ∀ a, ∃ x, F x a)
    (k : ir_carry F K K') (l : ir_carry F L L') (de : F e E) :
    rax_solution (Links K) e K L := by
  have d := tn_links left right k
  have mark : rw_at (Links K) e := rw_transfer d.flip de (rax_recover.mp s).1
  obtain ⟨A',B',t⟩ := un_support.mp mark
  obtain ⟨a,b⟩ := hs_name_carry t s d de
  have eq (x y z : X) : (K x y z ↔ A' x y z) ∧ (L x y z ↔ B' x y z) := by
    obtain ⟨i,xi⟩ := left x
    obtain ⟨j,yj⟩ := left y
    obtain ⟨m,zm⟩ := left z
    exact ⟨(k xi yj zm).trans (a xi yj zm).symm,(l xi yj zm).trans (b xi yj zm).symm⟩
  exact hs_replace_tables t (fun x y z => (eq x y z).1) (fun x y z => (eq x y z).2)

/-- Start with codes for rows. The occupied codes form a carrier on
    which the whole return holds. All entries of the original pair
    are read back there, including outputs with several old names. -/
theorem hs_name_separate (s : rax_solution (Links K) e K L) (idx : rw_indexed (Links K)) :
    ∃ (Y : Type) (U : Y → Y → Y → Prop) (F : X → Y → Prop) (E : Y),
      Bridge (Links K) (Links U) F ∧ F e E ∧
      (∀ a b, SameRow (Links U) a b → a=b) ∧
      ir_carry F K U ∧ ir_carry F L (hs_dual U) ∧
      (∃ f o, ReturnsAt U E f o) ∧ WholeComparison U ∧ hs_point_return U := by
  have mark := (rax_recover.mp s).1
  obtain ⟨o,f,M,D,P,w⟩ := mark
  obtain ⟨Y,W,F,d,sep⟩ := rw_construct w.1 idx
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨U',V',t⟩ := un_support.mp (rw_transfer d de ⟨o,f,M,D,P,w⟩)
  have dual : rax_solution W E U' (hs_dual U') :=
    hs_replace_tables t (fun _ _ _ => Iff.rfl) (hs_group_duality t).1
  obtain ⟨k,l⟩ := hs_name_carry s dual d de
  have links := tn_links d.left d.right k
  have distinct (a b : Y) (row : SameRow (Links U') a b) : a=b := by
    obtain ⟨x,xa⟩ := d.right a
    obtain ⟨y,yb⟩ := d.right b
    exact sep a b ((ir_push_row d xa yb).mp ((ir_push_row links xa yb).mpr row))
  have thin : Thin (Links U') := fun {a b} row ne => ne (distinct a b row)
  have axis : DistinctAxis (Links U') E := fun {a b} _ row => distinct b a row
  have sol := (hs_both_inputs dual).1
  exact ⟨Y,U',F,E,links,de,distinct,k,l,hs_name_back sol thin axis,hs_name_point sol thin axis⟩

/-- Conversely any such presentation supplies row codes. The receiving
    table need not be assumed separated in this direction. -/
theorem hs_name_reflect (left : ∀ x, ∃ a, F x a) (right : ∀ a, ∃ x, F x a)
    (k : ir_carry F K K') (l : ir_carry F L (hs_dual K'))
    (whole : WholeComparison K') (test : hs_point_return K') :
    (∃ e, rax_solution (Links K) e K L) ∧ rw_indexed (Links K) := by
  obtain ⟨E,f,o,r⟩ := comparison_one.mp whole
  have paths := (hs_point_paths r).mp test
  have s := (hs_path_pair r).mp paths
  obtain ⟨e,de⟩ := right E
  have h := hs_path_faces (Q := Links K') r paths (.inl rfl)
  obtain ⟨z,M,frame,_⟩ := pure_back h
  exact ⟨⟨e,hs_name_pull s left right k l de⟩,
    rw_indices (tn_links left right k) (rw_index_of_frame frame)⟩

#print axioms hs_name_carry
#print axioms hs_name_pull
#print axioms hs_name_separate
#print axioms hs_name_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
