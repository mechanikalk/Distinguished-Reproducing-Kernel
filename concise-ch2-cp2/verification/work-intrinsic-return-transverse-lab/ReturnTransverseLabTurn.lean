import ReturnTransverseLabPlane

/-! Incidence-preserving rotations and scalar pairs before any cycle test. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1000000
namespace Concise.TransverseLab

variable {F : Type} [Skew F]

def tilt (b : F) (x : Pt F) : Pt F :=
  (x.1 + -(x.2*b⁎), x.1*b + x.2)

theorem tilt_adjoint (b : F) (x y : Pt F) :
    h (tilt b x) y = h x (tilt (-b) y) := by
  change (x.1+ -(x.2*b⁎))*y.1⁎ + (x.1*b+x.2)*y.2⁎ =
    x.1*(y.1+ -(y.2*(-b)⁎))⁎ + x.2*(y.1*(-b)+y.2)⁎
  rw [cjN,mul_neg,neg_neg,mul_neg,cjA,cjA,cjN,cjM,cjM,cjJ,
    add_mul,add_mul,neg_mul,mulA,mulA,mulD,mulD,mul_neg,medial]

theorem tilt_scale (a b : F) (x : Pt F) :
    tilt b (sm a x) = sm a (tilt b x) := by
  apply pair_eq
  · change a*x.1 + -(a*x.2*b⁎) = a*(x.1 + -(x.2*b⁎))
    rw [mulA,mulD,mul_neg]
  change a*x.1*b+a*x.2 = a*(x.1*b+x.2)
  rw [mulA,mulD]

theorem tilt_twice (b : F) (x : Pt F) :
    tilt (-b) (tilt b x) =
      (x.1*(𝟭 + b*b⁎), x.2*(𝟭 + b*b⁎)) := by
  apply pair_eq
  · change x.1+ -(x.2*b⁎) + -((x.1*b+x.2)*(-b)⁎) = x.1*(𝟭+b*b⁎)
    rw [cjN,mul_neg,neg_neg,add_mul,medial,neg_add,add0,mulA,mulD,mul1]
  change (x.1+ -(x.2*b⁎))*(-b)+(x.1*b+x.2) = x.2*(𝟭+b*b⁎)
  rw [add_mul,mul_neg,neg_mul,mul_neg,neg_neg,medial,neg_add,zero_add,
    mulA,← (show b*b⁎=b⁎*b from Skew.normal b),addC,mulD,mul1]

def spin (b q : F) (x : Pt F) := sm q (tilt b x)

theorem spin_adjoint {b q : F} (hs : q⁎=q) (hc : ∀ a, q*a=a*q)
    (x y : Pt F) : h (spin b q x) y = h x (spin (-b) q y) := by
  unfold spin
  rw [h_left,tilt_adjoint,h_right,hs,hc]

theorem spin_undo {b q : F} (hc : ∀ a, q*a=a*q)
    (hn : q*q*(𝟭+b*b⁎)=𝟭) (x : Pt F) : spin (-b) q (spin b q x) = x := by
  unfold spin
  rw [tilt_scale,tilt_twice]
  have undo (a : F) : q*(q*(a*(𝟭+b*b⁎)))=a := by
    rw [← mulA q a,hc a,mulA a,← mulA q a,hc a,mulA a,← mulA q q,hn,mul1]
  exact pair_eq (undo _) (undo _)

theorem rotate (x : Pt F) (r : Q x pe) :
    ∃ g : Pt F → Pt F, (∀ y, ∃ z, g z=y) ∧ (∀ y z, h (g y) (g z)=h y z) ∧
      ∃ a, g x = sm a pe := by
  change h x pe = -𝟭 at r
  rw [h_e] at r
  obtain ⟨q,hs,hc,hn⟩ := Skew.normalize x.2
  change q*q*(𝟭+x.2*x.2⁎)=𝟭 at hn
  refine ⟨spin x.2 q,?_,?_,?_⟩
  · intro y
    have h2 : q*q*(𝟭+(-x.2)*(-x.2)⁎)=𝟭 := by
      rw [cjN,neg_mul,mul_neg,neg_neg,hn]
    have undo := spin_undo hc h2 y
    rw [neg_neg] at undo
    exact ⟨_,undo⟩
  · intro y z
    rw [spin_adjoint hs hc,spin_undo hc hn]
  refine ⟨q*(x.1 + -(x.2*x.2⁎)),pair_eq (mul1 _).symm ?_⟩
  change q*(x.1*x.2+x.2) = _ * (𝟬 : F)
  rw [r,neg_mul,one_mul,neg_add,mul_zero,mul_zero]

theorem paired {a : F} (ha : a ≠ 𝟬) (x y : Pt F) :
    Q x y ↔ Q (sm a x) (sm (Skew.inv a)⁎ y) := by
  change h x y = -𝟭 ↔ h (sm a x) (sm (Skew.inv a)⁎ y) = -𝟭
  rw [h_left,h_right,cjJ]
  constructor
  · intro hx
    rw [hx,neg_mul,one_mul,mul_neg,mulI ha]
  intro hx
  have e : a*(h x y * Skew.inv a) = a*((-𝟭) * Skew.inv a) := by
    rw [hx,neg_mul,one_mul,mul_neg,mulI ha]
  exact cancel_right (inv_live ha) (mul_cancel ha e)

theorem kept {x : Pt F} (inc : ∀ y, Q pe y → Q x y) : x=pe := by
  have he : h (pe : Pt F) pe ≠ 𝟬 := by rw [h_e]; exact Skew.one_ne_zero
  have f := same_half (fun w _ => inc w) he
  rw [h_e,h_e] at f
  change (𝟭 : F)=x.1 at f
  have k : Q (pe : Pt F) (-𝟭,𝟭) := sym _ _ ((h_e _).trans rfl)
  have l : x.1*(-𝟭)⁎ + x.2*𝟭⁎ = -𝟭 := inc _ k
  rw [← f,one_mul,cjN,cj1,mul1] at l
  exact pair_eq f.symm (add_cancel (l.trans (add0 _).symm))

end Concise.TransverseLab
