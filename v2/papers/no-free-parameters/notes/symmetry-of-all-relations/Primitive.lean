import PrimitiveLinear
import PrimitiveSections

/-!
Minimality is tested against *all* generated idempotents, including the
ones that are not symmetric. No ambient point labels occur in the test.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {w : Mass X} {C : Rule X} {H P R Q : Kernel X} {i j : X}

structure Primitive (C : Rule X) (H P : Kernel X) : Prop where
  mem : Generated H P
  nz : P ≠ (fun _ _ => 0)
  idem : C P P = P
  minimal : ∀ Q, Generated H Q → C Q Q = Q → C P Q = Q → C Q P = Q →
    Q ≠ (fun _ _ => 0) → Q = P

structure Atom (C : Rule X) (H P : Kernel X) : Prop extends Primitive C H P where
  sym : ∀ x y, P x y = P y x

abbrev Ray (C : Rule X) (H : Kernel X) := {P // Atom C H P}

def Inc (p q : Ray C H) : Prop := C p.val q.val = (fun _ _ => 0)

theorem nonzero_entry (ne : P ≠ fun _ _ => 0) : ∃ x y, P x y ≠ 0 := by
  apply Classical.byContradiction
  intro no
  apply ne
  funext x y
  exact Classical.byContradiction fun h => no ⟨x,y,h⟩

theorem primitive_of_compression
    (gen : Generated H P) (ne : P ≠ fun _ _ => 0) (idem : product xs w P P = P)
    (corner : ∀ B, Generated H B → ∃ r : Rat,
      product xs w (product xs w P B) P = fun x y => r * P x y) :
    Primitive (product xs w) H P := by
  refine ⟨gen,ne,idem,?_⟩
  intro Q g q pq qp nz
  obtain ⟨r,eq⟩ := corner Q g
  rw [pq,qp] at eq
  have e : Q = fun x y => r * Q x y := by
    calc
      Q = product xs w Q Q := q.symm
      _ = product xs w (fun x y => r * P x y) Q := congrArg (fun A => product xs w A Q) eq
      _ = _ := by rw [mul_scale_left,pq]
  obtain ⟨x,y,xy⟩ := nonzero_entry nz
  have ex : Q x y = r * Q x y := congrFun (congrFun e x) y
  have one : r = 1 := by grind only
  rw [one] at eq
  exact eq.trans (by funext a b; exact Rat.one_mul _)

theorem section_primitive (fix : product xs w H H = H) (hi : H i i ≠ 0) :
    Primitive (product xs w) H (sectionPoint H i) :=
  primitive_of_compression (sectionPoint_generated H i) (sectionPoint_nonzero hi)
    (sectionPoint_idempotent fix hi) (fun _ => sectionPoint_compression fix hi)

theorem section_atom (fix : product xs w H H = H) (sym : ∀ x y, H x y = H y x)
    (hi : H i i ≠ 0) : Atom (product xs w) H (sectionPoint H i) :=
  ⟨section_primitive fix hi,sectionPoint_symmetric sym i⟩

theorem supported_trans (assoc : ∀ A B E, C (C A B) E = C A (C B E))
    (hr : supported C H R) (rp : supported C R P) : supported C H P := by
  constructor
  · exact (congrArg (C H) rp.1.symm).trans
      ((assoc H R P).symm.trans (by rw [hr.1,rp.1]))
  · exact (congrArg (fun A => C A H) rp.2.symm).trans
      ((assoc P R H).trans (by rw [hr.2,rp.2]))

abbrev AssociativeProduct (xs : List X) (w : Mass X) :=
  ∀ A B E, product xs w (product xs w A B) E = product xs w A (product xs w B E)

/-- Minimality in a corner is minimality in the original algebra. -/
theorem Primitive.lift (p : Primitive (product xs w) R P) (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (r : product xs w R R = R) (hr : supported (product xs w) H R) :
    Primitive (product xs w) H P := by
  have rp := p.mem.supported_by r
  refine ⟨(generated_iff_supported fix).mpr (supported_trans assoc hr rp),p.nz,p.idem,?_⟩
  intro Q _ q pq qp
  exact p.minimal Q ((generated_iff_supported r).mpr (supported_trans assoc rp ⟨pq,qp⟩)) q pq qp

/-- A primitive symmetric P is exactly the projection constructed
from any of its own nonzero diagonal entries. -/
theorem Primitive.section_eq (p : Primitive (product xs w) H P)
    (assoc : AssociativeProduct xs w) (fix : product xs w H H = H) (hi : P i i ≠ 0) :
    sectionPoint P i = P := by
  have s := section_primitive p.idem hi
  have ps := s.mem.supported_by p.idem
  exact p.minimal _ (s.lift assoc fix p.idem (p.mem.supported_by fix)).mem s.idem ps.1 ps.2 s.nz

#print axioms nonzero_entry
#print axioms primitive_of_compression
#print axioms section_primitive
#print axioms section_atom
#print axioms supported_trans
#print axioms Primitive.lift
#print axioms Primitive.section_eq
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
