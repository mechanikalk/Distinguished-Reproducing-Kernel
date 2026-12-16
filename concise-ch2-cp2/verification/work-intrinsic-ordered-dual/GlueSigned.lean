import GlueLocal

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionGlue
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth
variable {X Y Z U V W : Pt F} {M N : Pt F → Pt F → Prop}

theorem negative_cell (X Y : Pt F) : negPoint X Y=po ↔ h X Y=𝟙 := by
  unfold negPoint kkMinus
  rw [hyperbolic_chart]
  constructor
  · intro eq
    have vanish := (AngularRead.negative_zero (cu (𝟙 + -h X Y))).mp (congrArg Prod.fst eq)
    rcases Fld.dec (𝟙 + -h X Y) 𝟘 with z|nz
    · exact neg_inj (neg_unique z)
    exact (mul_ne (mul_ne nz nz) nz vanish).elim
  intro eq
  rw [eq,addN,cu,zero_mul,zero_mul,chartInv_zero]
  rfl

theorem mirror_cube (x : F) :
    (cu (𝟙+x))†=cu (𝟙 + -x) ↔ x† = -x := by
  have flip : (cu (𝟙+x))† = cu (𝟙+x†) := by rw [cu,cu,cjM,cjM,cjA,cj1]
  rw [flip]
  constructor
  · intro eq
    have eq' := congrArg (fun t : F => t†) eq
    dsimp only at eq'
    rw [cu,cu,cjM,cjM,cjA,cj1,cjJ,cjM,cjM,cjA,cj1,cjN] at eq'
    have back : cu (𝟙 + -x†) = cu (𝟙 + - -x) := by rw [neg_neg]; exact eq'.symm
    rcases SixPhase.square_cases (read_squares eq back) with k|k
    · exact k
    rw [neg_neg] at k
    rw [k] at eq ⊢
    exact add_cancel (fixed_cube (by rw [cjA,cj1,k]) (by rw [cjA,cj1,cjN,k]) eq)
  intro sk
  rw [sk]

/-- A negative pole between the two returned labels reads the vanishing
    of the self-adjoint part of the original comparison. Both inner
    labels come from the identical ordered pair. -/
theorem nested_pole (X Y : Pt F) :
    negPoint (compactPoint X Y) (negPoint X Y) = po ↔ (h X Y)† = -(h X Y) := by
  refine (negative_cell _ _).trans ?_
  unfold negPoint kkMinus
  rw [hyperbolic_chart]
  let a := cu (𝟙+h X Y)
  let b := cu (𝟙 + -h X Y)
  change h (a,𝟘) (chartInv b,𝟘) = 𝟙 ↔ _
  rw [h,zero_mul,add0]
  constructor
  · intro e
    have conj := congrArg (fun t : F => t†) e
    dsimp only at conj
    rw [cjM,cjJ,cj1] at conj
    have eq := chart_inverse conj
    rw [chart_involutive] at eq
    exact (mirror_cube _).mp eq.symm
  intro sk
  have id : a†=b := (mirror_cube _).mpr sk
  have na : 𝟙+h X Y ≠ 𝟘 := by
    intro e
    have z := neg_unique e
    rw [z,cjN,cj1,neg_neg] at sk
    exact one_ne_neg_one sk.symm
  have nb : b≠𝟘 := id ▸ cj_ne (show a≠𝟘 from mul_ne (mul_ne na na) na)
  have eq := mulI nb
  rw [←chartInv_nonzero nb] at eq
  have conj := congrArg (fun t : F => t†) eq
  dsimp only at conj
  rw [cjM,cj1,show b†=a from (congrArg Fld.conj id.symm).trans (cjJ _)] at conj
  exact conj

theorem pole_on_ray (nx : X ≠ po) :
    negPoint (compactPoint (sm a X) X) (negPoint (sm a X) X) = po ↔ a† = -a := by
  refine (nested_pole _ _).trans ?_
  rw [h_sm_left,cjM,read_diag_fixed,←neg_mul,mulC a†,mulC (-a)]
  exact ⟨mul_cancel (norm_ne nx),fun e => by rw [e]⟩

#print axioms negative_cell
#print axioms mirror_cube
#print axioms nested_pole
#print axioms pole_on_ray
end Concise.FieldModel.SectionGlue
