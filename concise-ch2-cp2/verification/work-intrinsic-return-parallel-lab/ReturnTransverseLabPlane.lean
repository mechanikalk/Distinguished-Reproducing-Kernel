import ReturnTransverseLabAlgebra

/-! A two-coordinate skew Hermitian plane. Row incidence and the
reading of a direction are computed directly by left elimination. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1000000
namespace Concise.TransverseLab

abbrev Pt (F : Type) := F × F
variable {F : Type} [Skew F]

def h (x y : Pt F) : F := x.1 * y.1⁎ + x.2 * y.2⁎
def sm (a : F) (x : Pt F) : Pt F := (a*x.1,a*x.2)
def Q (x y : Pt F) := h x y = -𝟭
def po : Pt F := (𝟬,𝟬)
def pe : Pt F := (𝟭,𝟬)
def pf : Pt F := (𝟬,𝟭)
def flip (x : Pt F) : Pt F := (x.2,x.1)
def shift (x : Pt F) : Pt F := (x.1+𝟭,x.2)

omit [Skew F] in
theorem pair_eq {a b c d : F} (r : a=c) (s : b=d) : (a,b)=(c,d) := by
  rw [r,s]

theorem h_zero (x : Pt F) : h po x = 𝟬 := by
  change 𝟬 * x.1⁎ + 𝟬 * x.2⁎ = 𝟬
  rw [zero_mul,zero_mul,add0]

theorem h_e (x : Pt F) : h x pe = x.1 := by
  change x.1 * 𝟭⁎ + x.2 * 𝟬⁎ = x.1
  rw [cj1,cj0,mul_zero,add0,mul1]

theorem h_f (x : Pt F) : h x pf = x.2 := by
  change x.1 * 𝟬⁎ + x.2 * 𝟭⁎ = x.2
  rw [cj1,cj0,mul_zero,zero_add,mul1]

theorem h_sym (x y : Pt F) : (h x y)⁎ = h y x := by
  unfold h
  rw [cjA,cjM,cjM,cjJ,cjJ]

theorem sym (x y : Pt F) (r : Q x y) : Q y x := by
  change h x y = -𝟭 at r
  change h y x = -𝟭
  rw [← h_sym,r,cjN,cj1]

theorem h_left (a : F) (x y : Pt F) : h (sm a x) y = a * h x y := by
  change (a*x.1)*y.1⁎ + (a*x.2)*y.2⁎ = a*(x.1*y.1⁎ + x.2*y.2⁎)
  rw [mulD,mulA,mulA]

theorem h_right (a : F) (x y : Pt F) : h x (sm a y) = h x y * a⁎ := by
  rw [← h_sym,h_left,cjM,h_sym]

theorem h_flip (x y : Pt F) : h (flip x) (flip y) = h x y :=
  addC (x.2*y.2⁎) (x.1*y.1⁎)

theorem h_shift (x k : Pt F) : h (shift x) k = k.1⁎ + h x k := by
  change (x.1+𝟭)*k.1⁎ + x.2*k.2⁎ = k.1⁎+(x.1*k.1⁎ + x.2*k.2⁎)
  rw [add_mul,one_mul,addC _ k.1⁎,addA]

theorem sm_mul (a b : F) (x : Pt F) : sm a (sm b x) = sm (a*b) x :=
  pair_eq (mulA a b x.1).symm (mulA a b x.2).symm

theorem sm_one (x : Pt F) : sm 𝟭 x = x :=
  pair_eq (one_mul x.1) (one_mul x.2)

theorem radial_sm (c : F) (k : Pt F) : k = sm c k ∨ ¬ ∃ z, Q k z ∧ Q (sm c k) z := by
  rcases Skew.dec c 𝟭 with rfl|ne
  · exact .inl (sm_one k).symm
  refine .inr ?_
  rintro ⟨z,hk,hc⟩
  change h k z = -𝟭 at hk
  change h (sm c k) z = -𝟭 at hc
  rw [h_left,hk,mul_neg,mul1] at hc
  exact ne (neg_inj hc)

/-- Solve two independent rows by eliminating the first coordinate.
No determinant or scalar reordering is needed. -/
theorem eliminate {k x : Pt F} (hk : k.1 ≠ 𝟬) :
    (∃ c, x=sm c k) ∨ ∃ z, Q k z ∧ Q x z := by
  let c := x.1 * Skew.inv k.1
  have first : c*k.1=x.1 := by unfold c; rw [mulA,invM hk,mul1]
  obtain ⟨b,second⟩ := add_solve (c*k.2) x.2
  rcases Skew.dec b 𝟬 with rfl|hb
  · rw [add0] at second
    exact .inl ⟨c,pair_eq first.symm second.symm⟩
  obtain ⟨w,cw⟩ := add_solve (c * -𝟭) (-𝟭)
  obtain ⟨t,bt⟩ := solve hb w
  obtain ⟨u,ku⟩ := add_solve (k.2 * t) (-𝟭)
  obtain ⟨s,ks⟩ := solve hk u
  have row : k.1*s+k.2*t = -𝟭 := by rw [ks,addC,ku]
  refine .inr ⟨(s⁎,t⁎),?_,?_⟩
  · change k.1*s⁎⁎+k.2*t⁎⁎ = -𝟭
    rw [cjJ,cjJ,row]
  change x.1*s⁎⁎+x.2*t⁎⁎ = -𝟭
  rw [cjJ,cjJ,← first,← second,add_mul,← addA,mulA c k.1 s,mulA c k.2 t,← mulD,row,bt,cw]

theorem dep {k x : Pt F} (hk : k ≠ po)
    (r : k=x ∨ ¬ ∃ z, Q k z ∧ Q x z) : ∃ c, x=sm c k := by
  rcases r with rfl|no
  · exact ⟨𝟭,(sm_one _).symm⟩
  rcases Skew.dec k.1 𝟬 with z|a
  · have b : (flip k).1 ≠ 𝟬 := fun t => hk (pair_eq z t)
    rcases eliminate (x:=flip x) b with ⟨c,p⟩|⟨v,m,n⟩
    · exact ⟨c,congrArg flip p⟩
    refine (no ⟨flip v,?_,?_⟩).elim
    · exact (h_flip (flip k) v).trans m
    exact (h_flip (flip x) v).trans n
  exact (eliminate a).resolve_right no

theorem probe {x k : Pt F} (hk : h x k ≠ 𝟬) : ∃ c, Q x (sm c k) := by
  obtain ⟨t,p⟩ := solve hk (-𝟭)
  refine ⟨t⁎,?_⟩
  change h x (sm t⁎ k) = -𝟭
  rw [h_right,cjJ,p]

theorem same_half {k x y : Pt F}
    (s : ∀ w, (k=w ∨ ¬∃ z, Q k z ∧ Q w z) → (Q x w → Q y w))
    (hx : h x k ≠ 𝟬) : h x k = h y k := by
  obtain ⟨c,p⟩ := probe hx
  have q := s _ (radial_sm c k) p
  change h x (sm c k) = -𝟭 at p
  change h y (sm c k) = -𝟭 at q
  rw [h_right] at p q
  have hc : c⁎ ≠ 𝟬 := by
    intro t
    rw [t,mul_zero] at p
    exact minus_live p.symm
  exact cancel_right hc (p.trans q.symm)

/-- The positive inclusion version only requires the left coordinate
to be nonzero. The bidirectional version also handles zero. -/
theorem same_value {k x y : Pt F}
    (s : ∀ w, (k=w ∨ ¬∃ z, Q k z ∧ Q w z) → (Q x w ↔ Q y w)) :
    h x k=h y k := by
  rcases Skew.dec (h x k) 𝟬 with a|a
  · rcases Skew.dec (h y k) 𝟬 with b|b
    · exact a.trans b.symm
    exact (same_half (fun w r => (s w r).mpr) b).symm
  exact same_half (fun w r => (s w r).mp) a

theorem same_of_value {k x y : Pt F} (hk : k ≠ po) (v : h x k=h y k)
    (w : Pt F) (r : k=w ∨ ¬∃ z, Q k z ∧ Q w z) : Q x w ↔ Q y w := by
  obtain ⟨c,rfl⟩ := dep hk r
  change h x (sm c k) = -𝟭 ↔ h y (sm c k) = -𝟭
  rw [h_right,h_right,v]

theorem row_eq {x y : Pt F} (r : ∀ w, Q x w ↔ Q y w) : x=y := by
  have a : h x pe = h y pe := same_value (fun w _ => r w)
  have b : h x pf = h y pf := same_value (fun w _ => r w)
  rw [h_e,h_e] at a
  rw [h_f,h_f] at b
  exact pair_eq a b

end Concise.TransverseLab
