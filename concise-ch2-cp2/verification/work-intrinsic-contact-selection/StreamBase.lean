import BalanceModels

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

/-- Squared separation tested in the recovered norm order. -/
def NearSq (a b t : F) := Cone (t + -((a + -b)*(a + -b)†))

/-- Joining both tails allows their indices to advance independently.
    JointTail f f is the condition that f represents a point. -/
def JointTail (f g : Nat → F) :=
  ∀ t : F, Cone t → t ≠ 𝟘 → ∃ n : Nat, ∀ i j : Nat, n ≤ i → n ≤ j → NearSq (f i) (g j) t

theorem zero_gap (a : F) (ht : Cone t) : NearSq a a t := by
  unfold NearSq
  rw [addN,zero_mul,neg_zero,add0]
  exact ht

theorem tail_const (a : F) : JointTail (fun _ => a) (fun _ => a) :=
  fun _ ht _ => ⟨0,fun _ _ _ _ => zero_gap a ht⟩

theorem near_swap (h : NearSq a b t) : NearSq b a t := by
  unfold NearSq at *
  rw [show (b + -a)*(b + -a)†=(a + -b)*(a + -b)† by fring]
  exact h

theorem tail_flip (h : JointTail f g) : JointTail g f := by
  intro t ht nt
  obtain ⟨n,k⟩ := h t ht nt
  exact ⟨n,fun i j hi hj => near_swap (k j i hj hi)⟩

theorem tail_replace (h : JointTail f g) (left : ∀ n, f n=r n) (right : ∀ n, g n=s n) :
    JointTail r s := by
  intro t ht nt
  obtain ⟨n,k⟩ := h t ht nt
  exact ⟨n,fun i j hi hj => left i ▸ right j ▸ k i j hi hj⟩

theorem tail_eq_const (h : JointTail (fun _ => a) (fun _ => b)) : a=b := by
  let e := (a + -b)*(a + -b)†
  have he : Cone e := ⟨_,rfl⟩
  rcases Fld.dec (a + -b) 𝟘 with z|nz
  · exact neg_inj (neg_unique z).symm
  have ne : e≠𝟘 := mul_ne nz (cj_ne nz)
  let t := Fld.inv two*e
  have ht : Cone t := cone_prod (cone_inv cone_two (mulI two_ne)) he
  have twice : t+t=e := by
    calc
      _ = (two*Fld.inv two)*e := by unfold t; fring [two]
      _ = e := by rw [mulI two_ne,one_mul]
  have nt : t≠𝟘 := fun z => ne (twice.symm.trans (by rw [z,zero_add]))
  obtain ⟨n,all⟩ := h t ht nt
  have gap : Cone (t + -e) := all n n (Nat.le_refl n) (Nat.le_refl n)
  exact (nt (cone_complement ht gap (by rw [←addA,twice,addN]))).elim

#print axioms NearSq
#print axioms JointTail
#print axioms zero_gap
#print axioms tail_const
#print axioms near_swap
#print axioms tail_flip
#print axioms tail_replace
#print axioms tail_eq_const
end Concise.FieldModel.SectionLimit
