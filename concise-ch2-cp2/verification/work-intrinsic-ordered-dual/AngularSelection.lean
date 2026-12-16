import AngularMark

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-- The mark measurement exists from the incidence construction. -/
theorem mark_reading (F : Type) [Fld F] :
    ∃ t : F → F, ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘) := by
  refine ⟨fun z => projectionSquare 𝟙 z * inv four,?_⟩
  intro z uz
  apply (mark_spread uz _).mpr
  rw [mul_left_comm,mulI (a:=four) (mul_ne two_ne two_ne),mul1]

theorem mark_unique {A B : (Pt F → F) → F}
    (pa : Design.Positive A) (pb : Design.Positive B) (U V : Pt F → F)
    (ha : Angular (fun f => A (fun v => f (U v)))) (hb : Angular (fun f => B (fun v => f (V v))))
    (r t : F → F)
    (ra : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (r z,𝟘))
    (rb : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘))
    (da : A (fun v => r (U v)*r (U v)) = A (fun v => r (U v)))
    (db : B (fun v => t (V v)*t (V v)) = B (fun v => t (V v))) (f : F → F) :
    A (fun v => f (U v)) = B (fun v => f (V v)) := by
  obtain ⟨i,sq,_,_,a⟩ := (mark_rule pa U ha r ra).mp da
  obtain ⟨j,eq,_,_,b⟩ := (mark_rule pb V hb t rb).mp db
  rw [a f,b f]
  rcases square_cases (sq.trans eq.symm) with e|e
  · rw [e]
  rw [e,neg_neg]
  xring

/-- The positive angular test uses only a recovered spread and a diagonal
    equation. The number of samples occurs only in the constructed witness. -/
theorem mark_selection (F : Type) [Fld F] :
    (∃ (A : (Pt F → F) → F) (U : Pt F → F) (t : F → F),
      Design.Positive A ∧ Angular (fun f => A (fun v => f (U v))) ∧
      (∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) ∧
      A (fun v => t (U v)*t (U v)) = A (fun v => t (U v))) ↔
    ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  constructor
  · rintro ⟨A,U,t,pos,ang,read,diag⟩
    obtain ⟨i,_,_,good,_⟩ := (mark_rule pos U ang t read).mp diag
    exact ⟨_,good⟩
  rintro ⟨d,good⟩
  obtain ⟨i,sq,sk,_⟩ := (CycleForms.exact_iff d).mp good
  let A := fun f : Pt F → F => f (𝟙,𝟘)+f (-𝟙,𝟘)+f (i,𝟘)+f (-i,𝟘)
  have p : Design.Positive A := by
    intro P pt add _
    exact add _ _ (add _ _ (add _ _ (pt _) (pt _)) (pt _)) (pt _)
  have ang : Angular (fun f => A (fun v => f v.1)) := by
    intro r s u v
    dsimp only [A]
    rw [cj1,cneg,cjN,addA,addA]
    exact ClaudeModel.ph3 sq sk r s u v
  obtain ⟨t,read⟩ := mark_reading F
  refine ⟨A,Prod.fst,t,p,ang,read,(mark_rule p Prod.fst ang t read).mpr ?_⟩
  exact ⟨i,sq,sk,(CycleForms.exact_iff _).mpr ⟨_,sq,sk,fun _ => rfl⟩,fun _ => rfl⟩

/-- In the countable complex construction the single-row test is realized
    with no open premise. -/
theorem mark_model :
    ∃ (A : (Pt Euclid.Complex → Euclid.Complex) → Euclid.Complex)
      (U : Pt Euclid.Complex → Euclid.Complex) (t : Euclid.Complex → Euclid.Complex),
      Design.Positive A ∧ Angular (fun f => A (fun v => f (U v))) ∧
      (∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) ∧
      A (fun v => t (U v)*t (U v)) = A (fun v => t (U v)) :=
  (mark_selection _).mpr ⟨_,Euclid.complex_map⟩

/-- The earlier positive counterexample fails this very diagonal test,
    although the old angular and cubic reproduction laws still hold. -/
theorem mark_fails :
    ∃ (D : Type) (_ : Fld D) (A : (Pt D → D) → D) (U : Pt D → D),
      Separation D ∧ Design.Positive A ∧ Angular (fun f => A (fun v => f (U v))) ∧
      ∀ t : D → D, (∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) →
        A (fun v => t (U v)*t (U v)) ≠ A (fun v => t (U v)) := by
  obtain ⟨D,inst,z,r,s,sep,_,h,_,_⟩ := PhaseGrowth.bounded_six
  let A := fun f : Pt D → D => avg z r s (fun x => f (x,𝟘))
  have p : Design.Positive A := by
    intro P pt add sc
    exact add _ _ (sc r _ (add _ _ (pt (𝟙,𝟘)) (pt (-𝟙,𝟘))))
      (sc s _ (add _ _ (add _ _ (pt (z,𝟘)) (pt (-z,𝟘))) (add _ _ (pt (z†,𝟘)) (pt (-z†,𝟘)))))
  have ang : Angular (fun f => A (fun v => f v.1)) := h
  refine ⟨D,inst,A,Prod.fst,sep,p,ang,?_⟩
  intro t read diag
  obtain ⟨i,sq,_⟩ := (mark_rule p Prod.fst ang t read).mp diag
  exact sep.2.2.2.1 i sq

#print axioms mark_reading
#print axioms mark_unique
#print axioms mark_selection
#print axioms mark_model
#print axioms mark_fails
end Concise.FieldModel.AngularRead
