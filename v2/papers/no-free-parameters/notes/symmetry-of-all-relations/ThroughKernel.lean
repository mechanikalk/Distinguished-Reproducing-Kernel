import Joint

/-!
What if the intervening comparison must be the kernel itself? The answer
depends on whether the law applies to every table or to the comparisons
kept by K on both sides.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {H : Kernel X} {w : Mass X}

/-- The two equality probes suffice. Only nonzero masses are needed. -/
theorem through_kernel (enum : Enumeration xs) (r : Recognizes H)
    (pos : ∀ x, 0 < w x)
    (h : insert (product xs w) H = product xs w)
    (x y : X) : H x y * w y = tag H x y := by
  have eq := congrFun (congrFun (congrFun (congrFun h (tag H)) (tag H)) x) y
  unfold insert at eq
  rw [right_tag enum r,left_tag enum r,left_tag enum r] at eq
  have p := pos x
  grind only

theorem through_kernel_ones (enum : Enumeration xs) (r : Recognizes H) :
    insert (product xs (fun _ => 1)) H = product xs (fun _ => 1) ↔ H = tag H := by
  constructor
  · intro h
    funext x y
    simpa using through_kernel enum r (w := fun _ => 1)
      (fun _ => (by decide +kernel : (0 : Rat) < 1)) h x y
  · intro e
    exact (congrArg (insert (product xs (fun _ => 1))) e).trans
      ((rule_fixed_iff enum r _ (fun _ => (by decide +kernel : (0 : Rat) < 1))).mpr rfl)

/-- The imported geometry needs an empty row and a fork. For a diagonal
kernel the empty row would force both different fork rows to be equal. -/
theorem through_kernel_excludes_geometry (enum : Enumeration xs) (r : Recognizes H)
    (pos : ∀ x, 0 < w x)
    (h : insert (product xs w) H = product xs w)
    (e f i : X) : ¬ LocalBook.Pressure (fun x y => H x y = 0) e f i := by
  intro geo
  obtain ⟨o,empty⟩ := geo.reflection.origin
  have unique (x : X) : o = x := by
    apply Classical.byContradiction
    intro ne
    have a := through_kernel enum r pos h o x
    have diff : H o x ≠ H o o := fun eq => ne ((r o x).mp eq)
    simp [tag,diff] at a
    apply empty x
    have p := pos x
    grind only
  obtain ⟨x,y,_,ne,_,_⟩ := geo.moves.fork geo.reflection
  exact ne ((unique x).symm.trans (unique y))

/-- For a general associative law, K acts as identity on the tables that
factor through it on both sides. This restriction is explicit. -/
def supported (C : Rule X) (K A : Kernel X) := C K A = A ∧ C A K = A

theorem supported_insert {C : Rule X} {A : Kernel X}
    (a : supported C H A) (B : Kernel X) :
    insert C H A B = C A B := by
  unfold insert
  rw [a.2]

theorem supported_product {C : Rule X} {A B : Kernel X}
    (assoc : ∀ L M N, C (C L M) N = C L (C M N))
    (a : supported C H A) (b : supported C H B) :
    supported C H (C A B) :=
  ⟨by rw [← assoc,a.1],by rw [assoc,b.2]⟩

#print axioms through_kernel
#print axioms through_kernel_ones
#print axioms through_kernel_excludes_geometry
#print axioms supported_insert
#print axioms supported_product
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
