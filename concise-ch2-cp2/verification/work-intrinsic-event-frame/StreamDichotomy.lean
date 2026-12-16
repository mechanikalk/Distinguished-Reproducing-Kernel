import StreamCancel
import StreamSplit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {x u : F} {f : Nat → F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)
open SectionBalance

/-- A single positive sample u with N(u+x) ≤ x² fixes the negative sign. -/
theorem near_negative (hx : x†=x) (hu : Cone u) (nu : u≠𝟘)
    (close : NearSq (u+x) 𝟘 (x*x)) : Cone (-x) := by
  unfold NearSq at close
  rw [neg_zero,add0,cjA,cone_fixed hu,hx] at close
  apply cone_divide (cone_prod cone_two hu) (mul_ne two_ne nu)
  rw [show two*u*(-x) = (x*x + -((u+x)*(u+x))) + u*u by fring [two]]
  exact cone_join close (cone_prod hu hu)

/-- For positive approximants to a root of x² it suffices to test only
    the translated stream at the single tolerance x². -/
theorem square_test_sign (hx : x†=x) (pos : ∀ n, Cone (f n)) (live : ∀ n, f n≠𝟘)
    (sq : JointTail (fun n => f n*f n) (fun _ => x*x))
    (test : (∃ n : Nat, ∀ i, n ≤ i → NearSq (f i+x) 𝟘 (x*x)) ∨
      (∃ (v : F) (n : Nat), Cone v ∧ v≠𝟘 ∧
        ∀ i, n ≤ i → Cone ((f i+x)*(f i+x)† + -v))) :
    Cone x ∨ Cone (-x) := by
  rcases test with ⟨n,small⟩|⟨v,n,hv,nv,bound⟩
  · exact Or.inr (near_negative hx (pos n) (live n) (small n (Nat.le_refl n)))
  have prod : JointTail (fun i => (f i + -x)*(f i+x)) (fun _ => 𝟘) :=
    tail_replace (split_square_tail (p:=x) sq rfl) (fun _ => mulC _ _) (fun _ => rfl)
  have hit := tail_guarded (f:=fun i => f i + -x) (g:=fun i => f i+x) prod hv nv bound
  apply Or.inl
  apply tail_positive pos
  refine tail_replace (tail_add hit (tail_const x)) ?_ (fun _ => zero_add _)
  intro i
  dsimp only
  fring

/-- Radial uniqueness supplies the positive stream through a compact
    diagonal probe. Thus the small-or-separated alternative for Cauchy
    streams is equivalent to totality on fixed scalars. -/
theorem tail_dichotomy_iff (uniq : Range.Unique (Entries (compactPoint (F:=F)))) :
    (∀ g : Nat → F, JointTail g g → ∀ t : F, Cone t → t≠𝟘 →
      (∃ n : Nat, ∀ i, n ≤ i → NearSq (g i) 𝟘 t) ∨
      (∃ (v : F) (n : Nat), Cone v ∧ v≠𝟘 ∧ ∀ i, n ≤ i → Cone (g i*(g i)† + -v))) ↔
    (∀ x : F, x†=x → Cone x ∨ Cone (-x)) := by
  refine ⟨?_,fun signs _ hg _ ht nt => tail_dichotomy signs hg ht nt⟩
  intro test x hx
  rcases Fld.dec x 𝟘 with z|nx
  · exact Or.inl (z.symm ▸ cone_zero)
  have sq := cone_sq hx
  have ns := mul_ne nx nx
  obtain ⟨v,a,ha,eq⟩ := norm_probe sq ns
  have na : a≠𝟘 := fun z => mul_ne ns (diag_live v) (eq.symm.trans (by rw [z,zero_mul]))
  let f := fun n => a*(limitsAt (invDiag v) n).2
  have hf : JointTail f f := tail_mul (tail_const a) (tail_left (tail_columns uniq v))
  exact square_test_sign (f:=f) hx (fun n => cone_prod ha (lower_cone v n))
    (fun n => mul_ne na (lower_live v n)) (scaled_square (v:=v) uniq eq)
    (test _ (tail_add hf (tail_const x)) _ sq ns)

#print axioms near_negative
#print axioms square_test_sign
#print axioms tail_dichotomy_iff
end Concise.FieldModel.SectionLimit
