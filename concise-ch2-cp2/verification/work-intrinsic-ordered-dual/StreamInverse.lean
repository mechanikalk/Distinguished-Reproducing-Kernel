import StreamBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open SectionBalance
variable {F : Type} [Fld F] {a b t s : F} {f g : Nat → F}

theorem inv_live (ht : Cone t) (nt : t ≠ 𝟘) (lower : Cone (a*a† + -t)) : a ≠ 𝟘 := by
  intro h
  rw [h,zero_mul,zero_add] at lower
  exact nt (cone_complement ht lower (addN t))

/-- Clearing both live denominators returns exactly the original
    squared separation. -/
theorem inv_separation (na : a ≠ 𝟘) (nb : b ≠ 𝟘) :
    (a*a†)*(b*b†)*((Fld.inv a + -Fld.inv b)*(Fld.inv a + -Fld.inv b)†) =
      (a + -b)*(a + -b)† := by
  have cross : (a*b)*(Fld.inv a + -Fld.inv b) = b + -a := by
    calc
      _ = b*(a*Fld.inv a) + -(a*(b*Fld.inv b)) := by fring
      _ = _ := by rw [mulI na,mulI nb,mul1,mul1]
  calc
    _ = ((a*b)*(Fld.inv a + -Fld.inv b))*((a*b)*(Fld.inv a + -Fld.inv b))† := by fring
    _ = _ := by rw [cross]; fring

theorem near_inverse (ht : Cone t) (nt : t ≠ 𝟘) (hs : Cone s)
    (ha : Cone (a*a† + -t)) (hb : Cone (b*b† + -t))
    (close : NearSq a b (s*t*t)) : NearSq (Fld.inv a) (Fld.inv b) s := by
  have na := inv_live ht nt ha
  have nb := inv_live ht nt hb
  have live := mul_ne (mul_ne na (cj_ne na)) (mul_ne nb (cj_ne nb))
  have lower : Cone ((a*a†)*(b*b†) + -(t*t)) := by
    rw [show (a*a†)*(b*b†) + -(t*t) = (a*a† + -t)*(b*b†) + t*(b*b† + -t) by fring]
    exact cone_join (cone_prod ha ⟨b,rfl⟩) (cone_prod ht hb)
  unfold NearSq
  apply cone_divide (cone_prod ⟨a,rfl⟩ ⟨b,rfl⟩) live
  rw [mulD,mul_neg,inv_separation na nb]
  apply cone_chain (b:=s*t*t) _ close
  rw [show (a*a†)*(b*b†)*s + -(s*t*t) = s*((a*a†)*(b*b†) + -(t*t)) by fring]
  exact cone_prod hs lower

/-- With a common positive lower norm bound on both tails, only the prefix
    may contain zeros. The reciprocal tails agree and multiply back to one. -/
theorem tail_inverse (h : JointTail f g) (ht : Cone t) (nt : t ≠ 𝟘)
    (bound : ∃ m : Nat, ∀ i, m ≤ i → Cone (f i*(f i)† + -t) ∧ Cone (g i*(g i)† + -t)) :
    JointTail (fun n => Fld.inv (f n)) (fun n => Fld.inv (g n)) ∧
      JointTail (fun n => f n * Fld.inv (f n)) (fun _ => 𝟙) := by
  obtain ⟨m,lower⟩ := bound
  constructor
  · intro s hs ns
    obtain ⟨n,near⟩ := h (s*t*t) (cone_prod (cone_prod hs ht) ht) (mul_ne (mul_ne ns nt) nt)
    refine ⟨m+n,?_⟩
    intro i j hi hj
    exact near_inverse ht nt hs (lower i (Nat.le_trans (Nat.le_add_right m n) hi)).1
      (lower j (Nat.le_trans (Nat.le_add_right m n) hj)).2
      (near i j (Nat.le_trans (Nat.le_add_left n m) hi) (Nat.le_trans (Nat.le_add_left n m) hj))
  intro s hs _
  refine ⟨m,?_⟩
  intro i _ hi _
  change NearSq (f i * Fld.inv (f i)) 𝟙 s
  rw [mulI (inv_live ht nt (lower i hi).1)]
  exact zero_gap _ hs

#print axioms inv_live
#print axioms inv_separation
#print axioms near_inverse
#print axioms tail_inverse
end Concise.FieldModel.SectionLimit
