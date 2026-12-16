import GrowthExact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

/-- A constant row supplies e. Comparing any diagonal label with e
    gives the diagonal of a label from a symmetric pair of cells. -/
def SymmetricReturn (K : X → X → X) :=
  ∃ o, ∀ x, K o x = K o o ∧
    ∃ u v, K u v = K v u ∧ K (K u v) (K u v) = K (K x x) (K o o)

theorem constant_column (u : Pt F) : compactPoint u po = pe := by
  exact pair_eq (by fring [compactPoint,cu,h,po,pe]) rfl

theorem constant_row (u : Pt F) : compactPoint po u = pe := by
  exact pair_eq (by fring [compactPoint,cu,h,po,pe]) rfl

theorem symmetric_label (u v : Pt F) :
    compactPoint u v = compactPoint v u ↔
      ∃ t : F, t†=t ∧ compactPoint u v = (t,𝟘) := by
  have conj : (compactPoint u v).1† = (compactPoint v u).1 := by
    change (cu (𝟙+h u v))† = cu (𝟙+h v u)
    unfold cu
    rw [cjM,cjM,cjA,cj1,swap]
  constructor
  · intro eq
    exact ⟨_,conj.trans (congrArg Prod.fst eq.symm),rfl⟩
  rintro ⟨t,ft,p⟩
  rw [p]
  refine pair_eq ?_ rfl
  exact ft.symm.trans ((congrArg Fld.conj (congrArg Prod.fst p).symm).trans conj)

theorem comparison_read {t : F} (ft : t†=t) (x : Pt F) :
    compactPoint (t,𝟘) (t,𝟘) = compactPoint (compactPoint x x) pe ↔
      t*t = cu (𝟙+h x x) := by
  let a := 𝟙+h x x
  have fa : a†=a := by unfold a; rw [cjA,cj1,read_diag_fixed]
  have p : h (compactPoint x x) pe = cu a := by
    change h (cu a,𝟘) pe = cu a
    fring [h,pe]
  have q : h (t,(𝟘 : F)) (t,𝟘) = t*t := by rw [h,ft]; fring
  have fixed : (cu a)†=cu a := by rw [cu,cjM,cjM,fa]
  constructor
  · intro eq
    have v : cu (𝟙+h (t,𝟘) (t,𝟘)) = cu (𝟙+h (compactPoint x x) pe) :=
      congrArg Prod.fst eq
    rw [p,q] at v
    exact add_cancel (fixed_cube (by rw [cjA,cj1,cjM,ft]) (by rw [cjA,cj1,fixed]) v)
  intro val
  exact (ray_tables (q.trans (val.trans p.symm))).1

theorem symmetric_iff (F : Type) [Fld F] :
    SymmetricReturn (compactPoint (F:=F)) ↔ StableReturn (compactPoint (F:=F)) negPoint := by
  constructor
  · rintro ⟨o,all⟩
    have e := ((all po).1.symm).trans (constant_column o)
    apply (stable_iff F).mpr
    apply (fixed_norm_iff_one F).mpr
    intro z
    let x := (z,(𝟘 : F))
    obtain ⟨u,v,s,eq⟩ := (all x).2
    obtain ⟨t,ft,p⟩ := (symmetric_label u v).mp s
    rw [p,e] at eq
    have sq := (comparison_read ft x).mp eq
    let a := 𝟙+h x x
    have fa : a†=a := by unfold a; rw [cjA,cj1,read_diag_fixed]
    have na : a≠𝟘 := read_diag_positive x
    have nt : t≠𝟘 := by
      intro bad
      apply mul_ne (mul_ne na na) na
      exact sq.symm.trans (by rw [bad,mul_zero])
    have inv := mulI nt
    have norm : 𝟙+z*z† = a := by unfold a x; fring [h]
    refine ⟨a*Fld.inv t,by rw [cjM,fa,self_conj_inv ft inv],?_⟩
    rw [norm]
    calc
      _ = cu a * (Fld.inv t * Fld.inv t) := by fring [cu]
      _ = (t*Fld.inv t)*(t*Fld.inv t) := by rw [← sq]; fring
      _ = 𝟙 := by rw [inv,mul1]
  intro st
  refine ⟨po,fun x => ⟨(constant_row x).trans (constant_row po).symm,?_⟩⟩
  obtain ⟨b,_,_,_,fb,_,_,_,sq,_⟩ := coefficients st x
  let u := (b + -𝟙,(𝟘 : F))
  have show_b : 𝟙 + h u pe = b := by unfold u; fring [h,pe]
  have p : compactPoint u pe = (cu b,𝟘) := pair_eq (congrArg cu show_b) rfl
  have fix : (cu b)† = cu b := by rw [cu,cjM,cjM,fb]
  refine ⟨u,pe,(symmetric_label _ _).mpr ⟨_,fix,p⟩,?_⟩
  rw [p,constant_row]
  apply (comparison_read fix x).mpr
  rw [← sq]
  fring [cu]

/-- Without requiring the two cells to agree the iterated label
    equation always has a witness, even on the twisted model. -/
theorem unrestricted (F : Type) [Fld F] :
    let K := compactPoint (F:=F)
    ∃ o, ∀ x, K o x = K o o ∧
      ∃ u v, K (K u v) (K u v) = K (K x x) (K o o) := by
  intro K
  refine ⟨po,fun x => ⟨(constant_row x).trans (constant_row po).symm,?_⟩⟩
  obtain ⟨z,hz⟩ := norm_witness x
  obtain ⟨b,hb⟩ : ∃ b : F, b*b† = 𝟙*𝟙† + z*z† := Fld.pyth _ _
  rw [cj1,mul1,hz] at hb
  let u := (b + -𝟙,(𝟘 : F))
  have show_b : 𝟙 + h u pe = b := by unfold u; fring [h,pe]
  have p : K u pe = (cu b,𝟘) := pair_eq (congrArg cu show_b) rfl
  have q : K x x = (cu (𝟙+h x x),𝟘) := rfl
  have e : K po po = pe := constant_row po
  refine ⟨u,pe,?_⟩
  rw [p,q,e,← hb]
  exact (ray_tables (by fring [cu,h,pe])).1

/-- The pair of conditions uses only equality and the compact table. -/
theorem cell_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ SymmetricReturn (compactPoint (F:=F)) ∧
      ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x :=
  (PhaseGrowth.asymmetric_iff F).trans (and_congr (symmetric_iff F).symm Iff.rfl)

theorem cell_boosts (F : Type) [Fld F] :
    SymmetricReturn (compactPoint (F:=F)) ↔ Boosts F :=
  (symmetric_iff F).trans (boosts_iff F).symm

theorem cell_transfer (F : Type) [Fld F] :
    SymmetricReturn (compactPoint (F:=F)) ↔ DiagonalLift (compactPoint (F:=F)) :=
  (symmetric_iff F).trans (lift_iff F).symm

#print axioms SymmetricReturn
#print axioms constant_column
#print axioms constant_row
#print axioms symmetric_label
#print axioms comparison_read
#print axioms symmetric_iff
#print axioms unrestricted
#print axioms cell_selection
#print axioms cell_boosts
#print axioms cell_transfer
end Concise.FieldModel.PhaseGrowth
