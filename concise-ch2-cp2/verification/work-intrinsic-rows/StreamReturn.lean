import StreamCap
import StreamStrict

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

theorem tail_fixed_pair (norm : JointTail (fun n => f n*(f n)†) (fun _ => 𝟙))
    (x y : Pt F) (live : kkMinus (up x) (up y) ≠ 𝟘) :
    PlaneTail (fun n => negPoint (sm (f n) x) (sm (f n) y)) (fun _ => negPoint x y) := by
  have keep (p : Pt F) : PlaneTail (fun _ => p) (fun _ => p) :=
    ⟨tail_const _,tail_const _⟩
  exact ⟨tail_chart_live (tail_both_cubics norm (keep x) (keep y)).2 live,tail_const _⟩

/-- One turn on all Cauchy points. Its square reverses direction.
    On the original negative chart we can also invert at every live pair. -/
theorem common_turn (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (rep : Reproducing F) :
    ∃ f : Nat → F, JointTail f f ∧ (∀ n, (f n)† = -(f n)) ∧
      JointTail (fun n => f n*f n) (fun _ => -𝟙) ∧
      (∀ n v w y, compact (sm (f n) v) (boost w y) = boost v (compact (sm (f n) w) y)) ∧
      (∀ X Y, PlaneTail X Y →
        PlaneTail (fun n => sm (f n) (X n)) (fun n => sm (f n) (Y n)) ∧
        PlaneTail (fun n => sm (f n) (sm (f n) (X n))) (fun n => sm (-𝟙) (Y n))) ∧
      (∀ X Y Z W, PlaneTail X Y → PlaneTail Z W →
        PlaneTail (fun n => compactPoint (sm (f n) (X n)) (sm (f n) (Z n)))
          (fun n => compactPoint (Y n) (W n)) ∧
        JointTail (fun n => kkMinus (up (sm (f n) (X n))) (up (sm (f n) (Z n))))
          (fun n => kkMinus (up (Y n)) (up (W n)))) ∧
      (∀ x y, kkMinus (up x) (up y) ≠ 𝟘 →
        PlaneTail (fun n => negPoint (sm (f n) x) (sm (f n) y)) (fun _ => negPoint x y)) := by
  obtain ⟨f,g,h,p,sq,norm⟩ := transport_columns uniq rep
  exact ⟨f,tail_left h,fun n => (p n).1,sq,fun n => shift (p n).1,
    fun _ _ xy => ⟨tail_scaled (tail_left h) xy,tail_half_turn sq xy⟩,
    fun _ _ _ _ => tail_both_cubics norm,tail_fixed_pair norm⟩

theorem strict_skew {v : Pt F} (ne : invDiag v ≠ 𝟙) (norm : k*k† = (compactPoint v v).1)
    (n : Nat) : k*(limitsAt (invDiag v) n).2 ≠ k*(limitsAt (invDiag v) n).1 := by
  have nk : k≠𝟘 := fun e => diag_live v (norm.symm.trans (by rw [e,zero_mul]))
  exact fun eq => strict_columns ne n (mul_cancel nk eq)

theorem pole_escape (join : JointTail f g) (sk : ∀ n, (f n)† = -(f n))
    (prod : ∀ n, f n*g n = -𝟙) (gap : ∀ n, f n≠g n) :
    let L := fun i => (negPoint (sm (f i) pe) (sm (f i) pe)).1
    (∀ c, Cone c → ∃ m : Nat, ∀ i, m ≤ i → ¬ Cone (c + -(L i*(L i)†))) ∧
    ¬ JointTail L L := by
  intro L
  have escape : ∀ c, Cone c → ∃ m : Nat, ∀ i, m ≤ i → ¬ Cone (c + -(L i*(L i)†)) := by
    intro c hc
    obtain ⟨m,test⟩ := pole_selects join sk prod hc
    exact ⟨m,fun i hi h => gap i ((test i hi).mp h)⟩
  refine ⟨escape,?_⟩
  intro h
  obtain ⟨m,c,hc,bound⟩ := tail_bound h
  obtain ⟨n,bad⟩ := escape c hc
  exact bad (m+n) (Nat.le_add_left n m) (bound (m+n) (Nat.le_add_right m n))

#print axioms tail_fixed_pair
#print axioms common_turn
#print axioms strict_skew
#print axioms pole_escape
end Concise.FieldModel.SectionLimit
