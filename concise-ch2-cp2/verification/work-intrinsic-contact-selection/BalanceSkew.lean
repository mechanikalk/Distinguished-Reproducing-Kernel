import BalanceSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open PhaseGrowth CycleForms
variable {k : F}

/-- Positive cubic reproduction selects a moved scalar. A single
    compact test point absorbs the size of its skew difference. -/
theorem skew_diagonal (rep : Reproducing F) :
    ∃ (v : Pt F) (k : F), k† = -k ∧ k*k† = (compactPoint v v).1 := by
  obtain ⟨A,pos,avg⟩ := rep
  obtain ⟨x,nx⟩ := Design.moved_scalar (Design.on_projective pos)
    ((Design.chart_iff pos).mp avg)
  let z := x + -x†
  have nz : z≠𝟘 := fun eq => nx (neg_inj (neg_unique eq))
  have sk : z† = -z := by unfold z; fring
  let w := z*z†
  have nw := mul_ne nz (cj_ne nz)
  have cw : Cone w := ⟨z,rfl⟩
  obtain ⟨v,a,ha,eq⟩ := norm_probe cw nw
  let c := a*Fld.inv w
  have hc : c†=c := cone_fixed (cone_prod ha (cone_inv cw (mulI nw)))
  refine ⟨v,z*c,by rw [cjM,hc,sk,neg_mul],?_⟩
  rw [cjM,hc]
  calc
    _ = a*a*(w*Fld.inv w)*Fld.inv w := by unfold c w; fring
    _ = _ := by
      have iw : w*Fld.inv w=𝟙 := mulI nw
      rw [iw,mul1,eq,mulC (z*z†),mulA,iw,mul1]

/-- All finite approximants already satisfy the mixed product law
    in all directions. The only defect is in the scalar square. -/
theorem weighted_shift (sk : k† = -k) (norm : k*k†=d) (hp : Cone p) :
    (k*p)† = -(k*p) ∧ (k*p)*(k*p)† = d*(p*p) ∧
    ∀ (v w : Pt F) (y : P3 F), compact (sm (k*p) v) (boost w y) =
      boost v (compact (sm (k*p) w) y) := by
  have neg : (k*p)† = -(k*p) := by rw [cjM,cone_fixed hp,sk,neg_mul]
  exact ⟨neg,by rw [cjM,cone_fixed hp,←norm]; fring,shift neg⟩

/-- The compact two-turn test is now supplied by a single diagonal
    meeting. No completion condition at the other points is needed. -/
theorem one_meeting (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    {v : Pt F} (sk : k† = -k) (norm : k*k†=(compactPoint v v).1)
    (fit : Between (invDiag v) p) :
    let i := k*p
    i*i = -𝟙 ∧ i† = -i ∧ CycleForms.Compatible (sm i) ∧
    (∃ x y, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) x y) := by
  intro i
  obtain ⟨cp,bal⟩ := (chart_meet uniq v p).mp fit
  obtain ⟨neg,n,_⟩ := weighted_shift sk norm cp
  have unit : i*i†=𝟙 := n.trans bal
  have sq : i*i = -𝟙 := by
    rw [←unit,show i† = -i from neg,mul_neg,neg_neg]
  have h := (exact_iff (sm i)).mpr ⟨i,sq,neg,fun _ => rfl⟩
  exact ⟨sq,neg,h,(product_test F).mp ⟨_,h⟩⟩

#print axioms skew_diagonal
#print axioms weighted_shift
#print axioms one_meeting
end Concise.FieldModel.SectionBalance
