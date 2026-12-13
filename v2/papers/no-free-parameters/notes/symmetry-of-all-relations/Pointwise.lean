import InternalDomain

/-!
Entrywise multiplication would let a finite domain isolate every
nonzero comparison value by interpolation. No constant table is needed.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {w : Mass X} {H : Kernel X} {c : Rat}

def PointwiseClosed (H : Kernel X) :=
  ∀ A B, Generated H A → Generated H B → Generated H (fun x y => A x y * B x y)

/-- Start at H/c. To erase v while retaining c, replace A by
(A ⊙ H − v A)/(c − v). Each operation stays in the generated space. -/
private theorem erase_values (gen : Generated H H) (cl : PointwiseClosed H)
    (nz : c ≠ 0) (vs : List Rat) :
    ∃ A, Generated H A ∧ (∀ x y, H x y = c → A x y = 1) ∧
      ∀ x y, H x y ∈ vs → H x y ≠ c → A x y = 0 := by
  induction vs with
  | nil =>
    refine ⟨_,Generated.scale c⁻¹ gen,?_,fun _ _ h => False.elim (by contradiction)⟩
    intro x y eq
    rw [eq]
    exact Rat.inv_mul_cancel _ nz
  | cons v vs ih =>
    obtain ⟨A,ha,keep,drop⟩ := ih
    by_cases eq : c = v
    · refine ⟨A,ha,keep,?_⟩
      intro x y mem ne
      exact drop x y ((List.mem_cons.mp mem).resolve_left (fun h => ne (h.trans eq.symm))) ne
    have nc : c-v ≠ 0 := by grind only
    refine ⟨_,Generated.scale (c-v)⁻¹ (.add (cl A H ha gen) (.scale (-v) ha)),?_,?_⟩
    · intro x y h
      rw [keep x y h,h]
      have hv : 1 * c + -v * 1 = c-v := by grind only
      rw [hv]
      exact Rat.inv_mul_cancel _ nc
    · intro x y mem ne
      rcases List.mem_cons.mp mem with h|h
      · rw [h]
        grind only
      · rw [drop x y h ne]
        grind only

/-- All nonzero level indicators can be generated. The zero level
requires a separate argument if the domain lacks the all-ones table. -/
theorem level_generated (enum : Enumeration xs) (gen : Generated H H)
    (cl : PointwiseClosed H) (nz : c ≠ 0) :
    Generated H (fun x y => if H x y = c then 1 else 0) := by
  obtain ⟨A,ha,keep,drop⟩ := erase_values gen cl nz (xs.flatMap (fun x => xs.map (H x)))
  suffices eq : A = fun x y => if H x y = c then 1 else 0 from eq ▸ ha
  funext x y
  split
  · next h => exact keep x y h
  · next h =>
    exact drop x y (List.mem_flatMap.mpr ⟨x,enum.full x,
      List.mem_map.mpr ⟨y,enum.full y,rfl⟩⟩) h

theorem tag_generated (enum : Enumeration xs) (fix : product xs w H H = H)
    (diag : ∀ x, H x x = c) (nz : c ≠ 0) (cl : PointwiseClosed H) :
    Generated H (tag H) := by
  have gen := (generated_iff_supported fix).mpr ⟨fix,fix⟩
  unfold tag
  simp only [diag]
  exact level_generated enum gen cl nz

theorem pointwise_excludes_geometry (enum : Enumeration xs) (r : Recognizes H)
    (pos : ∀ x, 0 < w x) (fix : product xs w H H = H)
    (diag : ∀ x, H x x = c) (nz : c ≠ 0) (cl : PointwiseClosed H) (e f i : X) :
    ¬ LocalBook.Pressure (fun x y => H x y = 0) e f i :=
  BoolTest.equality_excludes_geometry enum r pos
    ((tag_generated enum fix diag nz cl).supported_by fix) e f i

#print axioms level_generated
#print axioms tag_generated
#print axioms pointwise_excludes_geometry
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
