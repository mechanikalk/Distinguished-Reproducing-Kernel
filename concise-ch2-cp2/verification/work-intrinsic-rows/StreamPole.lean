import StreamPlane
import StreamCancel

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance
variable {r s f g j l₁ l₂ : Nat → F}

open CycleForms PhaseGrowth

theorem tail_chart_live (hit : JointTail f (fun _ => a)) (na : a≠𝟘) :
    JointTail (fun n => chartInv (f n)) (fun _ => chartInv a) := by
  obtain ⟨t,ht,nt,eq⟩ := split_tolerance (show Cone (a*a†) from ⟨a,rfl⟩)
    (mul_ne na (cj_ne na))
  obtain ⟨m,small⟩ := hit t ht nt
  refine tail_chart hit ht nt ⟨m,?_⟩
  intro i hi
  exact ⟨near_cutoff (cone_diff _) eq (near_swap (small i m hi (Nat.le_refl m))),
    near_cutoff (cone_diff _) eq (zero_gap a ht)⟩

theorem no_unit_near (ht : Cone t) (nt : t≠𝟘) (eq : two*(t+t)=𝟙) :
    ¬ NearSq 𝟙 𝟘 t := by
  intro h
  unfold NearSq at h
  rw [neg_zero,add0,cj1,mul1] at h
  apply nt
  apply cone_complement ht (cone_join h (cone_join ht ht))
  calc
    _ = two*(t+t) + -𝟙 := by fring [two]
    _ = 𝟘 := by rw [eq,addN]

/-- A Cauchy inverse along a vanishing denominator forces exact
    vanishing after finitely many stages, even in an unordered model. -/
theorem chart_at_zero (hit : JointTail f (fun _ => 𝟘)) :
    JointTail (fun n => chartInv (f n)) (fun n => chartInv (f n)) ↔
    ∃ m : Nat, ∀ i, m ≤ i → f i=𝟘 := by
  constructor
  · intro h
    have prod : JointTail (fun n => f n*chartInv (f n)) (fun _ => 𝟘) :=
      tail_replace (tail_mul hit h) (fun _ => rfl) (fun _ => zero_mul _)
    obtain ⟨t,ht,nt,eq⟩ := split_tolerance (cone_one (F:=F)) Fld.one_ne_zero
    obtain ⟨m,small⟩ := prod t ht nt
    refine ⟨m,?_⟩
    intro i hi
    rcases Fld.dec (f i) 𝟘 with z|nz
    · exact z
    have near : NearSq (f i*chartInv (f i)) 𝟘 t := small i i hi hi
    rw [chartInv_nonzero nz,mulI nz] at near
    exact (no_unit_near ht nt eq near).elim
  rintro ⟨m,z⟩ t ht _
  refine ⟨m,?_⟩
  intro i j hi hj
  dsimp only
  rw [z i hi,z j hj]
  exact zero_gap _ ht

theorem pole_at_mark (a : F) :
    kkMinus (up (sm a pe)) (up (sm a pe)) = cu (𝟙 + -(a*a†)) := by
  unfold kkMinus
  rw [hyperbolic_chart,h_sm_left,h_sm_right,h_pe]
  change cu (𝟙 + -(a*(a†*𝟙))) = _
  rw [mul1]

theorem pole_iff_square (sk : a† = -a) :
    kkMinus (up (sm a pe)) (up (sm a pe)) = 𝟘 ↔ a*a = -𝟙 := by
  rw [pole_at_mark,sk,mul_neg,neg_neg]
  constructor
  · intro h
    rcases Fld.dec (𝟙 + a*a) 𝟘 with z|nz
    · exact neg_unique z
    exact (mul_ne (mul_ne nz nz) nz h).elim
  intro eq
  rw [eq,addN,cu,zero_mul,zero_mul]

#print axioms tail_chart_live
#print axioms no_unit_near
#print axioms chart_at_zero
#print axioms pole_at_mark
#print axioms pole_iff_square
end Concise.FieldModel.SectionLimit
