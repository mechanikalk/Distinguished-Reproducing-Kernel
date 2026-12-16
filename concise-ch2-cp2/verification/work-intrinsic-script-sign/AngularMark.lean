import AngularOne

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

/-- Only unit inputs are inspected here. They arise as the live
    support of a positive angular sample. -/
theorem mark_spread (uz : z*z† = 𝟙) (t : F) :
    RowSpread Q pe pf po pe (z*z,𝟘) (t,𝟘) ↔ projectionSquare 𝟙 z = four*t := by
  have e := spread_graph (show (𝟙 : F)*𝟙† = 𝟙 by xring) uz t
  rw [mul1] at e
  exact e

/-- Diagonal composition on the recovered spread row at the original
    mark. The denominator cancels, and no test on other rows is needed. -/
theorem mark_return (p : Sampled S L) (u : ∀ z, S z → z*z† = 𝟙) (t : F → F)
    (read : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) :
    (L (fun z => t z*t z) = L t) ↔
    (L (fun z => projectionSquare 𝟙 z * projectionSquare z 𝟙) =
      projectionSquare 𝟙 𝟙 * L (fun z => projectionSquare 𝟙 z)) := by
  have c (z : F) (sz : S z) := (mark_spread (u z sz) _).mp (read z (u z sz))
  have a : L (fun z => projectionSquare 𝟙 z) = four*L t :=
    (agree p _ _ c).trans (scale p four t)
  have b : L (fun z => projectionSquare 𝟙 z * projectionSquare z 𝟙) =
      four*four*L (fun z => t z*t z) := by
    refine (agree p _ _ ?_).trans (scale p _ (fun z => t z*t z))
    intro z sz
    rw [show projectionSquare z 𝟙 = projectionSquare 𝟙 z by xring [projectionSquare],c z sz]
    xring
  have nf : (four : F) ≠ 𝟘 := mul_ne two_ne two_ne
  rw [a,b,projection_diag (show (𝟙 : F)*𝟙† = 𝟙 by xring),←mulA four four]
  exact ⟨congrArg (fun v : F => four*four*v),mul_cancel (mul_ne nf nf)⟩

/-- Exact return of one existing comparison row pins down the entire
    angular functional on arbitrary scalar observations, up to orientation. -/
theorem mark_rule (pos : Design.Positive A) (U : Pt F → F)
    (h : Angular (fun f => A (fun v => f (U v)))) (t : F → F)
    (read : ∀ z, z*z† = 𝟙 → RowSpread Q pe pf po pe (z*z,𝟘) (t z,𝟘)) :
    (A (fun v => t (U v)*t (U v)) = A (fun v => t (U v))) ↔
    ∃ i : F, i*i = -𝟙 ∧ i† = -i ∧ CycleForms.Compatible (sm i) ∧
      ∀ f : F → F, A (fun v => f (U v)) = f 𝟙 + f (-𝟙) + f i + f (-i) := by
  have one : (𝟙 : F)*𝟙† = 𝟙 := by xring
  constructor
  · intro ret
    obtain ⟨S,M,p,_,e,u,_⟩ := unit_support pos U h
    have eq := (mark_return p u t read).mp (by rw [e,e]; exact ret)
    rw [e,e] at eq
    obtain ⟨R,N,r,ang,k,w,sx,all,_⟩ := one_diagonal pos U h one eq
    have common := fun z sz => (all z).mp sz
    obtain ⟨i,si,sq,sk⟩ := relative r ang w sx common
    rw [cj1,mul1] at sq sk
    have good := (CycleForms.exact_iff (sm i)).mpr ⟨i,sq,sk,fun _ => rfl⟩
    refine ⟨i,sq,sk,good,?_⟩
    intro f
    exact (k f).symm.trans (whole_average r ang w sx si (by rw [mul1,sq]) common f)
  rintro ⟨i,sq,sk,_,all⟩
  have ui : i*i† = 𝟙 := by rw [sk,mul_neg,sq,neg_neg]
  have opp (z : F) (e : z*z† = 𝟙) : -z*(-z)† = 𝟙 := by
    rw [cjN,neg_mul,mul_neg,neg_neg,e]
  have pin (z : F) (uz : z*z† = 𝟙) (v : F) (r : projectionSquare 𝟙 z = four*v) : t z = v :=
    mul_cancel (show (four : F) ≠ 𝟘 from mul_ne two_ne two_ne)
      (((mark_spread uz _).mp (read z uz)).symm.trans r)
  have f := pin 𝟙 one 𝟙 (by xring [projectionSquare,four,two])
  have g := pin (-𝟙) (opp _ one) 𝟙 (by xring [projectionSquare,four,two])
  have j := pin i ui 𝟘 (by unfold projectionSquare; rw [sk]; xring)
  have l := pin (-i) (opp i ui) 𝟘 (by unfold projectionSquare; rw [cjN,sk]; xring)
  refine (all (fun z => t z*t z)).trans (Eq.trans ?_ (all t).symm)
  dsimp only
  rw [f,g,j,l]
  xring

#print axioms mark_spread
#print axioms mark_return
#print axioms mark_rule
end Concise.FieldModel.AngularRead
