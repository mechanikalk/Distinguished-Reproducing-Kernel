import Primitive

/-!
A nonzero generated idempotent P determines a principal left ideal.
Its nonzero elements generate that entire ideal exactly when P is
primitive. Symmetry of P and positivity of the weights are unnecessary.
-/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Joint
variable {X : Type} {xs : List X} {w : Mass X} {H P A : Kernel X}

/-- Any nonzero member A of the principal left ideal can generate P. -/
def SimpleLeft (C : Rule X) (H P : Kernel X) :=
  ∀ A, Generated H A → A ≠ (fun _ _ => 0) → C A P = A →
    ∃ B, Generated H B ∧ C B A = P

private theorem mul_generator (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) {U V : Kernel X}
    (u : Generated H U) (v : Generated H V) : Generated H (product xs w U V) :=
  (generated_iff_supported fix).mpr
    (supported_product assoc (u.supported_by fix) (v.supported_by fix))

/-- Multiplying P on the left by generated tables gives exactly the
generated tables fixed by right multiplication by P. -/
theorem principal_left_iff (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (gen : Generated H P) (idem : product xs w P P = P) :
    (∃ B, Generated H B ∧ product xs w B P = A) ↔
      Generated H A ∧ product xs w A P = A := by
  constructor
  · rintro ⟨B,b,rfl⟩
    exact ⟨mul_generator assoc fix b gen,by rw [assoc,idem]⟩
  · exact fun ⟨a,e⟩ => ⟨A,a,e⟩

/-- Pick any nonzero entry of A. The scaled section product D has
D ⋆ A ⋆ D = D, while D ⋆ A agrees with H on the chosen column. -/
private theorem extract_column (fix : product xs w H H = H) (a : Generated H A)
    {i j : X} (ne : A i j ≠ 0) :
    ∃ D, Generated H D ∧ product xs w (product xs w D A) D = D ∧
      ∀ x, product xs w D A x j = H x j := by
  let D := fun x y => (A i j)⁻¹ * dyad H j i x y
  refine ⟨D,.scale _ (.section j i),?_,?_⟩
  · have c := scaled_dyad_compression fix a (A i j)⁻¹ i j
    dsimp only at c
    rw [Rat.inv_mul_cancel _ ne] at c
    exact c.trans (by funext x y; exact Rat.one_mul _)
  · intro x
    unfold D
    rw [scaled_dyad_left fix a,Rat.mul_comm _ (H x j),Rat.mul_assoc,
      Rat.inv_mul_cancel _ ne,Rat.mul_one]

/-- The generated idempotent Q = P ⋆ D ⋆ A is nonzero below P.
Minimality forces Q = P and gives the required multiplier P ⋆ D. -/
theorem Primitive.simpleLeft (p : Primitive (product xs w) H P)
    (assoc : AssociativeProduct xs w) (fix : product xs w H H = H) :
    SimpleLeft (product xs w) H P := by
  intro A a nz ap
  obtain ⟨i,j,ne⟩ := nonzero_entry nz
  obtain ⟨D,d,dad,col⟩ := extract_column fix a ne
  let B := product xs w P D
  have b : Generated H B := mul_generator assoc fix p.mem d
  let Q := product xs w B A
  have q : Generated H Q := mul_generator assoc fix b a
  have pq : product xs w P Q = Q := by
    unfold Q B
    rw [← assoc,← assoc P P,p.idem]
  have qp : product xs w Q P = Q := by
    unfold Q
    rw [assoc,ap]
  have qb : product xs w Q B = B := by
    unfold B
    rw [← assoc Q P D,qp]
    unfold Q B
    rw [assoc P D A,assoc P _ D,dad]
  have idem : product xs w Q Q = Q := by
    change product xs w Q (product xs w B A) = Q
    rw [← assoc,qb]
  have nq : Q ≠ (fun _ _ => 0) := by
    intro zero
    have loss : product xs w A (product xs w D A) = fun _ _ => 0 := by
      calc
        _ = product xs w A Q := by unfold Q B; rw [assoc P D A,← assoc A P,ap]
        _ = _ := by rw [zero,mul_zero_right]
    have test : product xs w A (product xs w D A) i j = product xs w A H i j := by
      change (xs.map (fun z => A i z * w z * product xs w D A z j)).sum = _
      simp only [col]
      rfl
    rw [loss,(a.supported_by fix).2] at test
    exact ne test.symm
  exact ⟨B,b,p.minimal Q q idem pq qp nq⟩

theorem primitive_iff_simpleLeft (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (gen : Generated H P) (nz : P ≠ fun _ _ => 0)
    (idem : product xs w P P = P) :
    Primitive (product xs w) H P ↔ SimpleLeft (product xs w) H P := by
  refine ⟨fun p => p.simpleLeft assoc fix,fun simple => ⟨gen,nz,idem,?_⟩⟩
  intro Q genQ idQ pq qp ne
  obtain ⟨B,_,eq⟩ := simple Q genQ ne qp
  calc
    Q = product xs w P Q := pq.symm
    _ = product xs w (product xs w B Q) Q := by rw [eq]
    _ = P := by rw [assoc,idQ,eq]

/-- Every subset of the principal left ideal that contains a nonzero
element and is stable under left multiplication fills the whole ideal.
The conclusion applies in particular to invariant linear subspaces. -/
def IrreducibleLeft (C : Rule X) (H P : Kernel X) :=
  ∀ S : Kernel X → Prop,
    (∀ A, S A → Generated H A ∧ C A P = A) →
    (∀ B A, Generated H B → S A → S (C B A)) →
    (∃ A, S A ∧ A ≠ fun _ _ => 0) →
    ∀ A, Generated H A → C A P = A → S A

theorem simpleLeft_iff_irreducibleLeft (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (gen : Generated H P) (idem : product xs w P P = P) :
    SimpleLeft (product xs w) H P ↔ IrreducibleLeft (product xs w) H P := by
  constructor
  · rintro simple S sub stable ⟨A,sa,nz⟩ B b bp
    obtain ⟨a,ap⟩ := sub A sa
    obtain ⟨L,l,eq⟩ := simple A a nz ap
    have sp : S P := eq ▸ stable L A l sa
    exact bp ▸ stable B P b sp
  · intro irr A a nz ap
    let S := fun M => ∃ B, Generated H B ∧ product xs w B A = M
    have sub : ∀ M, S M → Generated H M ∧ product xs w M P = M := by
      rintro _ ⟨B,b,rfl⟩
      exact ⟨mul_generator assoc fix b a,by rw [assoc,ap]⟩
    have stable : ∀ B M, Generated H B → S M → S (product xs w B M) := by
      rintro B _ b ⟨L,l,rfl⟩
      exact ⟨_,mul_generator assoc fix b l,assoc B L A⟩
    have left : S A := ⟨H,(generated_iff_supported fix).mpr ⟨fix,fix⟩,(a.supported_by fix).1⟩
    exact irr S sub stable ⟨A,left,nz⟩ P gen idem

theorem primitive_iff_irreducibleLeft (assoc : AssociativeProduct xs w)
    (fix : product xs w H H = H) (gen : Generated H P) (nz : P ≠ fun _ _ => 0)
    (idem : product xs w P P = P) :
    Primitive (product xs w) H P ↔ IrreducibleLeft (product xs w) H P :=
  (primitive_iff_simpleLeft assoc fix gen nz idem).trans
    (simpleLeft_iff_irreducibleLeft assoc fix gen idem)

#print axioms simpleLeft_iff_irreducibleLeft
#print axioms primitive_iff_irreducibleLeft
#print axioms principal_left_iff
#print axioms Primitive.simpleLeft
#print axioms primitive_iff_simpleLeft
end Concise.NativeIncidenceDiagram.SymmetryTest.Joint
