import BCnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n u v x : X}

theorem bpo_diff (w : rw_marked Q e o f M D P)
    (hu : Whole Q e o u) (hv : Whole Q e o v) (xv : IntrinsicSum Q x v u) :
    Whole Q e o x := by
  obtain ⟨t,vt⟩ := (an_group w).reversible.onto v o
  exact whole_add w hu (whole_neg w hv vt) (ro_back w xv vt)

/-- Divisibility of a signed row is decided on its count magnitude. -/
theorem bpo_decide (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (hu : Whole Q e o u) : BPEven Q e o n u ∨ ¬ BPEven Q e o n u := by
  rcases hu with h|⟨a,ha,au⟩
  · rcases cd_decide w prime.1 h with hit|miss
    · exact .inl (bhc_signed hit)
    exact .inr (fun ev => miss (bp_even_count w prime h ev))
  rcases cd_decide w prime.1 ha with hit|miss
  · exact .inl (bp_even_neg w (bhc_signed hit) au)
  exact .inr (fun ev => miss (bp_even_count w prime ha (bp_even_neg w ev (an_swap w au))))

/-- Remove the prime only when it divides both sides of bx = a.
    The count clearing x decreases strictly at each removal. -/
theorem bpo_parity (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (rx : ZRational Q e o x) :
    (∃ b a, Whole Q e o b ∧ am_mul Q e o b x a ∧ Whole Q e o a ∧ ¬ BPEven Q e o n a) ∨
    (∃ b a, Whole Q e o b ∧ ¬ BPEven Q e o n b ∧ am_mul Q e o b x a ∧
      Whole Q e o a ∧ BPEven Q e o n a) := by
  obtain ⟨d,t,hd,nd,ht,dx⟩ := rx
  let result :=
    (∃ b a, Whole Q e o b ∧ am_mul Q e o b x a ∧ Whole Q e o a ∧ ¬ BPEven Q e o n a) ∨
    (∃ b a, Whole Q e o b ∧ ¬ BPEven Q e o n b ∧ am_mul Q e o b x a ∧
      Whole Q e o a ∧ BPEven Q e o n a)
  refine row_count_descent w (fun b => ∀ a, ¬ SameRow Q b o →
    Whole Q e o a → am_mul Q e o b x a → result) ?_ hd t nd ht dx
  intro b hb ih a nb ha bx
  rcases bpo_decide w prime ha with ev|oa
  · rcases cd_decide w prime.1 hb with ⟨c,hc,nc⟩|miss
    · obtain ⟨r,hr,nr⟩ := ev
      obtain ⟨s,cx,_⟩ := am_total w (cd_axis w hc) x
      have sr := (am_cancel w prime.2.1 (bhc_assoc w nc cx bx) nr).mpr am_refl
      have drop := cd_drop w hc prime.1 nb (aq_comm w nc (cd_axis w hc)) prime.2.2.1
      exact ih c hc drop r (fun co => nb ((am_zero w nc).mpr (.inr co))) hr
        (am_move w cx am_refl am_refl sr)
    exact .inr ⟨b,a,.inl hb,fun eb => miss (bp_even_count w prime hb eb),bx,ha,ev⟩
  exact .inl ⟨b,a,.inl hb,bx,ha,oa⟩

#print axioms bpo_diff
#print axioms bpo_decide
#print axioms bpo_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
