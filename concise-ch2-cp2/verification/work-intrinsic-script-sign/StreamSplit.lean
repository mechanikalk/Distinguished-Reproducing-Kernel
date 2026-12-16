import StreamSquare

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q : F} {f : Nat → F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance PhaseGrowth

theorem nonzero_translate (miss : ∀ a, ¬ JointTail f (fun _ => a)) (p : F) :
    ¬ JointTail (fun n => f n + p) (fun _ => 𝟘) := by
  intro hit
  apply miss (-p)
  refine tail_replace (tail_add hit (tail_const (-p))) ?_ (fun _ => zero_add _)
  intro n
  dsimp only
  rw [addA,addN,add0]

/-- A square can descend even when neither of its two linear factors vanishes.
    The product represents zero in the tail relation. -/
theorem split_square_tail (sq : JointTail (fun n => f n*f n) (fun _ => q))
    (root : p*p=q) :
    JointTail (fun n => (f n+p)*(f n + -p)) (fun _ => 𝟘) := by
  refine tail_replace (tail_add sq (tail_const (-(p*p)))) ?_ ?_
  · intro n
    dsimp only
    fring
  intro n
  dsimp only
  rw [root,addN]

/-- A missing meeting in a field with fixed roots gives two nonzero,
    pointwise self-adjoint Cauchy tails with zero product. -/
theorem split_missing_column (uniq : Range.Unique (Entries (compactPoint (F:=F))))
    (cx : ComplexOverFixed F) (v : Pt F) (miss : ¬ ∃ a, Between (invDiag v) a) :
    ∃ f g : Nat → F, JointTail f f ∧ JointTail g g ∧
      (¬ JointTail f (fun _ => 𝟘)) ∧ (¬ JointTail g (fun _ => 𝟘)) ∧
      JointTail (fun n => f n*g n) (fun _ => 𝟘) ∧
      ∀ n, (f n)†=f n ∧ (g n)†=g n := by
  obtain ⟨p,fp,root⟩ := (fixed_readout F).mp ((complex_iff F).mp cx).1 v
  let L := fun n => (limitsAt (invDiag v) n).2
  have h : JointTail L L := tail_left (tail_columns uniq v)
  have no : ∀ a, ¬ JointTail L (fun _ => a) :=
    fun a hit => miss ⟨a,(lower_descends uniq v a).mp hit⟩
  refine ⟨fun n => L n+p,fun n => L n + -p,tail_add h (tail_const p),
    tail_add h (tail_const (-p)),nonzero_translate no p,nonzero_translate no (-p),
    split_square_tail (lower_square uniq v) root,?_⟩
  intro n
  have fix : (L n)† = L n := cone_fixed (lower_cone v n)
  dsimp only
  rw [cjA,cjA,cjN,fix,fp]
  exact ⟨rfl,rfl⟩

/-- Even with radial uniqueness, positive reproduction and a central unit
    reply, the Cauchy tails modulo JointTail can have zero divisors. -/
theorem phase_with_zero_divisors :
    ∃ (D : Type) (_ : Fld D),
      Range.Unique (Entries (compactPoint (F:=D))) ∧ ComplexOverFixed D ∧ Reproducing D ∧
      Replies (𝟙 : D) ∧ (¬ ∃ p, Between (invDiag (pe : Pt D)) p) ∧
      ∃ f g : Nat → D, JointTail f f ∧ JointTail g g ∧
        (¬ JointTail f (fun _ => 𝟘)) ∧ (¬ JointTail g (fun _ => 𝟘)) ∧
        JointTail (fun n => f n*g n) (fun _ => 𝟘) ∧
        ∀ n, (f n)†=f n ∧ (g n)†=g n := by
  obtain ⟨D,inst,uniq,cx,rep,unit,miss⟩ := phase_without_meeting
  exact ⟨D,inst,uniq,cx,rep,unit,miss,split_missing_column uniq cx pe miss⟩

#print axioms nonzero_translate
#print axioms split_square_tail
#print axioms split_missing_column
#print axioms phase_with_zero_divisors
end Concise.FieldModel.SectionLimit
