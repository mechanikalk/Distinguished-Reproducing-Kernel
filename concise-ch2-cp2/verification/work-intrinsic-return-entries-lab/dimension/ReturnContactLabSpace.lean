import ReturnTransverseLabTurn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.TransverseLab.Three

theorem pair_eq {A B : Type} {a c : A} {b d : B} (u : a=c) (v : b=d) :
    (a,b)=(c,d) := by rw [u,v]

abbrev Pt (F : Type) := F × TransverseLab.Pt F
variable {F : Type} [Skew F]
def h (x y : Pt F) : F := x.1*y.1⁎ + TransverseLab.h x.2 y.2
def sm (a : F) (x : Pt F) : Pt F := (a*x.1,TransverseLab.sm a x.2)
def Q (x y : Pt F) := h x y = -𝟭
def po : Pt F := (𝟬,𝟬,𝟬)
def pe : Pt F := (𝟭,𝟬,𝟬)
def pf : Pt F := (𝟬,𝟭,𝟬)
def pg : Pt F := (𝟬,𝟬,𝟭)
def flip (x : Pt F) : Pt F := (x.2.1,x.1,x.2.2)
def swap (x : Pt F) : Pt F := (x.1,x.2.2,x.2.1)
def shift (x : Pt F) : Pt F := (x.1+𝟭,x.2)
def head (x : Pt F) : TransverseLab.Pt F := (x.1,x.2.1)
def include2 (v : TransverseLab.Pt F) : Pt F := (v.1,v.2,𝟬)

theorem h_head (x y : Pt F) : h x y = TransverseLab.h (head x) (head y) + x.2.2*y.2.2⁎ :=
  (addA _ _ _).symm

theorem head_pair (x : Pt F) (w : TransverseLab.Pt F) :
    h x (include2 w) = TransverseLab.h (head x) w := by
  rw [h_head]
  change TransverseLab.h (head x) w + x.2.2*𝟬⁎ = _
  rw [cj0,mul_zero,add0]

theorem h_zero (x : Pt F) : h po x = 𝟬 := by
  change 𝟬 * x.1⁎ + TransverseLab.h TransverseLab.po x.2 = 𝟬
  rw [zero_mul,TransverseLab.h_zero,add0]

theorem h_e (x : Pt F) : h x pe = x.1 :=
  (head_pair x TransverseLab.pe).trans (TransverseLab.h_e _)

theorem h_f (x : Pt F) : h x pf = x.2.1 :=
  (head_pair x TransverseLab.pf).trans (TransverseLab.h_f _)

theorem h_g (x : Pt F) : h x pg = x.2.2 := by
  change x.1*𝟬⁎ + TransverseLab.h x.2 TransverseLab.pf = _
  rw [cj0,mul_zero,zero_add,TransverseLab.h_f]

theorem h_sym (x y : Pt F) : (h x y)⁎ = h y x := by
  unfold h
  rw [cjA,cjM,cjJ,TransverseLab.h_sym]

theorem sym (x y : Pt F) (r : Q x y) : Q y x := by
  change h x y = -𝟭 at r
  change h y x = -𝟭
  rw [← h_sym,r,cjN,cj1]

theorem h_left (a : F) (x y : Pt F) : h (sm a x) y = a * h x y := by
  change (a*x.1)*y.1⁎ + TransverseLab.h (TransverseLab.sm a x.2) y.2 =
    a*(x.1*y.1⁎ + TransverseLab.h x.2 y.2)
  rw [mulD,mulA,TransverseLab.h_left]

theorem h_right (a : F) (x y : Pt F) : h x (sm a y) = h x y * a⁎ := by
  rw [← h_sym,h_left,cjM,h_sym]

theorem h_flip (x y : Pt F) : h (flip x) (flip y) = h x y :=
  add_left_comm _ _ _

theorem h_swap (x y : Pt F) : h (swap x) (swap y) = h x y :=
  congrArg (fun a => x.1*y.1⁎ + a) (TransverseLab.h_flip x.2 y.2)

theorem h_shift (x k : Pt F) : h (shift x) k = k.1⁎ + h x k := by
  change (x.1+𝟭)*k.1⁎ + TransverseLab.h x.2 k.2 =
    k.1⁎+(x.1*k.1⁎ + TransverseLab.h x.2 k.2)
  rw [add_mul,one_mul,addC _ k.1⁎,addA]

theorem sm_mul (a b : F) (x : Pt F) : sm a (sm b x) = sm (a*b) x :=
  pair_eq (mulA a b x.1).symm (TransverseLab.sm_mul a b x.2)

theorem sm_one (x : Pt F) : sm 𝟭 x = x :=
  pair_eq (one_mul x.1) (TransverseLab.sm_one x.2)

theorem radial_sm (c : F) (k : Pt F) : k = sm c k ∨ ¬ ∃ z, Q k z ∧ Q (sm c k) z := by
  rcases Skew.dec c 𝟭 with rfl|ne
  · exact .inl (sm_one k).symm
  refine .inr ?_
  rintro ⟨z,hk,hc⟩
  change h k z = -𝟭 at hk
  change h (sm c k) z = -𝟭 at hc
  rw [h_left,hk,mul_neg,mul1] at hc
  exact ne (neg_inj hc)


/-- Test two planes through the pivot. If either row test admits a
positive common contact, it also does so in the full space. -/
theorem eliminate {k x : Pt F} (hk : k.1 ≠ 𝟬)
    (none : ¬ ∃ z, Q k z ∧ Q x z) : ∃ c, x=sm c k := by
  have axis {a b : Pt F} (nz : a.1 ≠ 𝟬) (no : ¬ ∃ z, Q a z ∧ Q b z) :
      ∃ c, head b=TransverseLab.sm c (head a) := by
    apply (TransverseLab.eliminate (k:=head a) (x:=head b) nz).resolve_right
    rintro ⟨z,p,q⟩
    exact no ⟨include2 z,(head_pair a z).trans p,(head_pair b z).trans q⟩
  obtain ⟨c,hc⟩ := axis hk none
  obtain ⟨d,hd⟩ := axis (a:=swap k) (b:=swap x) hk (by
    rintro ⟨z,p,q⟩
    exact none ⟨swap z,(h_swap (swap k) z).trans p,(h_swap (swap x) z).trans q⟩)
  have eq : c*k.1=d*k.1 := (congrArg Prod.fst hc).symm.trans (congrArg Prod.fst hd)
  obtain rfl := cancel_right hk eq
  exact ⟨c,pair_eq (congrArg Prod.fst hc)
    (pair_eq (congrArg Prod.snd hc) (congrArg Prod.snd hd))⟩

theorem dep {k x : Pt F} (hk : k ≠ po)
    (r : k=x ∨ ¬ ∃ z, Q k z ∧ Q x z) : ∃ c, x=sm c k := by
  rcases r with rfl|no
  · exact ⟨𝟭,(sm_one _).symm⟩
  have pivot {a b : Pt F} (nz : a.2.1 ≠ 𝟬) (miss : ¬ ∃ z, Q a z ∧ Q b z) :
      ∃ c, b=sm c a := by
    obtain ⟨c,p⟩ := eliminate (k:=flip a) (x:=flip b) nz (by
      rintro ⟨z,q,r⟩
      exact miss ⟨flip z,(h_flip (flip a) z).trans q,(h_flip (flip b) z).trans r⟩)
    exact ⟨c,congrArg flip p⟩
  rcases Skew.dec k.1 𝟬 with z|a
  · rcases Skew.dec k.2.1 𝟬 with w|b
    · have live : k.2.2 ≠ 𝟬 := fun u => hk (pair_eq z (pair_eq w u))
      obtain ⟨c,p⟩ := pivot (a:=swap k) (b:=swap x) live (by
        rintro ⟨z,p,q⟩
        exact no ⟨swap z,(h_swap (swap k) z).trans p,(h_swap (swap x) z).trans q⟩)
      exact ⟨c,congrArg swap p⟩
    exact pivot b no
  exact eliminate a no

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
  have c : h x pg=h y pg := same_value (fun w _ => r w)
  rw [h_g,h_g] at c
  exact pair_eq a (pair_eq b c)

#print axioms pair_eq
#print axioms Pt
#print axioms h
#print axioms sm
#print axioms Q
#print axioms po
#print axioms pe
#print axioms pf
#print axioms pg
#print axioms flip
#print axioms swap
#print axioms shift
#print axioms head
#print axioms include2
#print axioms h_head
#print axioms head_pair
#print axioms h_zero
#print axioms h_e
#print axioms h_f
#print axioms h_g
#print axioms h_sym
#print axioms sym
#print axioms h_left
#print axioms h_right
#print axioms h_flip
#print axioms h_swap
#print axioms h_shift
#print axioms sm_mul
#print axioms sm_one
#print axioms radial_sm
#print axioms eliminate
#print axioms dep
#print axioms probe
#print axioms same_half
#print axioms same_value
#print axioms same_of_value
#print axioms row_eq
end Concise.TransverseLab.Three

