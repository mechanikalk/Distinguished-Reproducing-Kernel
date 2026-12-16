import AngularSelection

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

variable {A : (Pt F → F) → F}

/-- The exact gap between spread and its square is a represented norm.
    The gap is also the product of spread with quadrance. -/
theorem spread_gap (uz : z*z† = 𝟙) {t : F}
    (read : RowSpread Q pe pf po pe (z*z,𝟘) (t,𝟘)) :
    let r := (z*z + -(z†*z†))*inv four
    t*t + r*r† = t := by
  intro r
  have e := (mark_spread uz t).mp read
  have nf : (four : F) ≠ 𝟘 := mul_ne two_ne two_ne
  have rr : four*r = z*z + -(z†*z†) := by
    unfold r
    rw [mul_left_comm,mulI nf,mul1]
  have base : projectionSquare 𝟙 z * projectionSquare 𝟙 z +
      (z*z + -(z†*z†))*(z*z + -(z†*z†))† =
      four * (z*z†) * projectionSquare 𝟙 z := by
    xring [projectionSquare,four,two]
  rw [uz,mul1,e,←rr] at base
  apply mul_cancel (mul_ne nf nf)
  refine Eq.trans ?_ (base.trans ?_)
  · xring [four,two]
  xring

/-- Any norm-weighted sum has nonincreasing diagonal. No survival
    inequality has been imposed here. -/
theorem mark_bound (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) (t : F → F)
    (read : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) :
    NormBelow Q pe pf (A (fun v => t (U v)*t (U v)),𝟘) (A (fun v => t (U v)),𝟘) := by
  let g := fun z : F => (z*z + -(z†*z†))*inv four
  obtain ⟨S,M,p,_,e,u,_⟩ := unit_support pos U h
  have step := agree p (fun z => t z*t z + g z*(g z)†) t
    (fun z sz => spread_gap (u z sz) (read z (u z sz)))
  rw [plus p] at step
  rcases live_support pos U with zero|⟨_,N,_,n,test⟩
  · rw [zero t,zero (fun z => t z*t z)]
    exact norm_refl (model_tests F).1.geometry.spine (model_axis _)
  obtain ⟨a,na,_⟩ := test g
  have ng : M (fun z => g z*(g z)†) = a*a† :=
    (e _).trans ((n _).symm.trans na)
  rw [ng,e,e] at step
  refine ⟨(a*a†,𝟘),(model_norm_iff _).mpr ⟨a,rfl⟩,?_⟩
  exact (model_plus_iff _ _ _).mpr (pair_eq step.symm rfl)

/-- The actual row mass is independent of the angular sampling rule.
    The reference is not required to belong to the support. -/
theorem mark_mass (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) (t : F → F)
    (read : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) :
    A (fun v => t (U v)) = two := by
  obtain ⟨S,M,p,ang,e,u,_⟩ := unit_support pos U h
  obtain ⟨con,_,m,_⟩ := moments p ang
  have n := star p (fun z => z*z)
  rw [m,cj0] at n
  have test : M (fun z => four*t z) = M (fun z => two + z*z + (z*z)†) := by
    apply agree p
    intro z sz
    rw [←(mark_spread (u z sz) _).mp (read z (u z sz)),
      projection_expand (show (𝟙 : F)*𝟙† = 𝟙 by xring) (u z sz)]
    xring
  rw [scale p,plus p,plus p,m,n,con,add0,add0,e t,mulC two] at test
  exact mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne) test

/-- One inequality in the original incidence order forces equality.
    No field order, selection from a list, or preassigned phase is used. -/
theorem no_decrease_iff (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) (t : F → F)
    (read : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) :
    NormBelow Q pe pf (A (fun v => t (U v)),𝟘) (A (fun v => t (U v)*t (U v)),𝟘) ↔
    ∃ i : F, i*i = -𝟙 ∧ i† = -i ∧ CycleForms.Compatible (sm i) ∧
      ∀ f : F → F, A (fun v => f (U v)) = f 𝟙 + f (-𝟙) + f i + f (-i) := by
  refine Iff.trans ?_ (mark_rule pos U h t read)
  have s := (model_tests F).1.geometry.spine
  constructor
  · intro up
    exact congrArg Prod.fst (norm_antisymm s (mark_bound pos U h t read) up)
  intro eq
  rw [eq]
  exact norm_refl s (model_axis _)

/-- Full angular reproduction may strictly decrease this particular row,
    even with a signed partner and the positive cubic comparison law. -/
theorem strict_loss :
    ∃ (D : Type) (_ : Fld D) (A : (Pt D → D) → D) (U : Pt D → D) (t : D → D),
      Separation D ∧ Design.Positive A ∧ Angular (fun f => A (fun v => f (U v))) ∧
      (∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) ∧
      NormBelow Q pe pf (A (fun v => t (U v)*t (U v)),𝟘) (two,𝟘) ∧
      ¬ NormBelow Q pe pf (two,𝟘) (A (fun v => t (U v)*t (U v)),𝟘) := by
  obtain ⟨D,inst,A,U,sep,pos,ang,fail⟩ := mark_fails
  obtain ⟨t,read⟩ := mark_reading D
  refine ⟨D,inst,A,U,t,sep,pos,ang,read,?_⟩
  rw [←mark_mass pos U ang t read]
  refine ⟨mark_bound pos U ang t read,?_⟩
  intro up
  exact fail t read ((mark_rule pos U ang t read).mpr ((no_decrease_iff pos U ang t read).mp up))

#print axioms spread_gap
#print axioms mark_bound
#print axioms mark_mass
#print axioms no_decrease_iff
#print axioms strict_loss
end Concise.FieldModel.AngularRead
