import StreamBase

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

/-- Convergence of represented norms to a nonzero old scalar forces
    the limit to be represented. No completeness principle is needed.
    Test at the fixed precision N(p)/2, then use 2px=p²+x²−(p−x)². -/
theorem norm_tail_closed (hp : p†=p) (norm : ∀ n, Cone (f n))
    (h : JointTail f (fun _ => p)) : Cone p := by
  rcases Fld.dec p 𝟘 with e|np
  · exact e.symm ▸ cone_zero
  have sq := cone_sq hp
  let t := Fld.inv two*(p*p)
  have twice : t+t=p*p := by
    calc
      _ = (two*Fld.inv two)*(p*p) := by unfold t; fring [two]
      _ = _ := by rw [mulI two_ne,one_mul]
  have ht : Cone t := cone_prod (cone_inv cone_two (mulI two_ne)) sq
  have nt : t≠𝟘 := fun z => mul_ne np np (twice.symm.trans (by rw [z,zero_add]))
  obtain ⟨n,small⟩ := h t ht nt
  let x := f n
  have near : NearSq x p t := small n n (Nat.le_refl _) (Nat.le_refl _)
  have hx : Cone x := norm n
  have star := cone_fixed hx
  have diff : Cone (t + -((x + -p)*(x + -p))) := by
    unfold NearSq at near
    rw [cjA,cjN,hp,star] at near
    exact near
  have nx : x≠𝟘 := by
    intro z
    have bad : t + (t + -((x + -p)*(x + -p)))=𝟘 := by
      rw [←addA,twice,z]
      fring
    exact nt (cone_complement ht diff bad)
  apply cone_divide (cone_prod cone_two hx) (mul_ne two_ne nx)
  rw [show two*x*p = t + (t + -((x + -p)*(x + -p))) + x*x from by
    rw [←addA,twice]; fring [two]]
  exact cone_join (cone_join ht diff) (cone_prod hx hx)

theorem lower_cone (v : Pt F) (n : Nat) :
    Cone ((limitsAt (invDiag v) n).2) :=
  (slope_facts (inv_data v).1 n).2.1

theorem upper_cone (v : Pt F) (n : Nat) :
    Cone ((limitsAt (invDiag v) n).1) :=
  (slope_facts (inv_data v).1 n).1

theorem lower_live (v : Pt F) (n : Nat) : (limitsAt (invDiag v) n).2 ≠ 𝟘 := by
  obtain ⟨hq,_,nq,_⟩ := inv_data v
  have prod := (slope_facts hq n).2.2.2.2.2
  exact fun z => nq (prod.symm.trans (by rw [z,mul_zero]))

theorem tail_pointwise (h : JointTail f f) (eq : ∀ n, f n = g n) : JointTail f g :=
  tail_replace h (fun _ => rfl) eq

#print axioms norm_tail_closed
#print axioms lower_cone
#print axioms upper_cone
#print axioms lower_live
#print axioms tail_pointwise
end Concise.FieldModel.SectionLimit
