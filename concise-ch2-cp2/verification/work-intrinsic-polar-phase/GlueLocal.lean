import StreamModels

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

theorem zero_cell (X Y : Pt F) : compactPoint X Y = po ↔ Q X Y := by
  constructor
  · intro e
    apply (Q_iff_kernel _ _).mpr
    rw [kk_up]
    exact congrArg Prod.fst e
  intro h0
  change (cu (𝟙 + h X Y),𝟘) = po
  unfold Q at h0
  rw [h0,addN,cu,zero_mul,zero_mul]
  rfl

theorem scalar_on_live (nx : X ≠ po) (eq : sm a X = sm b X) : a=b := by
  have e := congrArg (fun z => h z X) eq
  dsimp only at e
  rw [h_sm_left,h_sm_left,mulC a,mulC b] at e
  exact mul_cancel (norm_ne nx) e

/-- The only measured block is spatial. The input and boost direction
    at this test are the same point. No equation between two points. -/
theorem self_probe (nx : X ≠ po) :
    (compact U (boost X (𝟘,X))).2 = (boost X (compact U (𝟘,X))).2 ↔
    ∃ a : F, a† = -a ∧ U=sm a X := by
  constructor
  · intro slide
    let s := h X X
    have ns : s ≠ 𝟘 := norm_ne nx
    let a := Fld.inv s * -(h X U)
    have eq : sm s U = sm (-(h X U)) X := slide
    have e : U = sm a X := by
      have l : sm (Fld.inv s) (sm s U) = U :=
        pair_eq (inv_cancel (mulI ns) _) (inv_cancel (mulI ns) _)
      rw [←l,eq]
      exact pair_eq (mulA _ _ _).symm (mulA _ _ _).symm
    refine ⟨a,?_,e⟩
    rw [e] at eq
    have scale : sm s (sm a X) = sm (s*a) X :=
      pair_eq (mulA _ _ _).symm (mulA _ _ _).symm
    rw [scale,h_sm_right] at eq
    have k := scalar_on_live nx eq
    change s*a = -(a†*s) at k
    apply mul_cancel ns
    rw [mul_neg,k,neg_neg,mulC]
  rintro ⟨a,sa,rfl⟩
  exact congrArg Prod.snd (shift sa X X (𝟘,X))

theorem adjacent_scales (xy : Q X Y) :
    Q (sm a X) (sm b Y) ↔ a*b†=𝟙 := by
  unfold Q at *
  rw [h_sm_left,h_sm_right,←mulA,xy,mul_neg,mul1]
  exact ⟨neg_inj, fun e => congrArg Neg.neg e⟩

theorem skew_edge (xy : Q X Y) (sb : b† = -b) :
    Q (sm a X) (sm b Y) ↔ a*b = -𝟙 := by
  refine (adjacent_scales (a:=a) (b:=b) xy).trans ?_
  rw [sb,mul_neg]
  exact ⟨fun e => (neg_neg _).symm.trans (congrArg Neg.neg e),fun e => by rw [e,neg_neg]⟩

theorem mixed_single_edge (xy : Q X Y) (uv : Q U V)
    (step : (compact U (boost Y (𝟘,X))).2 = (boost X (compact V (𝟘,X))).2) :
    let a := h X V
    U=sm a X ∧ a*a = -𝟙 ∧ a† = -a := by
  intro a
  have test : sm (h X Y) U = sm (-(h X V)) X := step
  unfold Q at xy uv
  rw [xy] at test
  have e : U = sm a X := by
    have k := congrArg (sm (-𝟙)) test
    refine Eq.trans ?_ (k.trans ?_)
    · apply pair_eq <;> dsimp only [sm] <;> fring
    apply pair_eq <;> dsimp only [sm,a] <;> fring
  rw [e,h_sm_left] at uv
  exact ⟨e,uv,forced_skew uv⟩

#print axioms zero_cell
#print axioms scalar_on_live
#print axioms self_probe
#print axioms adjacent_scales
#print axioms skew_edge
#print axioms mixed_single_edge
end Concise.FieldModel.SectionGlue
