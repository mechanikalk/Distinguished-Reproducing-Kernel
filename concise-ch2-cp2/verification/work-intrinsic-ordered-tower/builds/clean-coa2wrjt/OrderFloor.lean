import ConstructedField

/- Rational approximations using a bounded search in an ordered field
   whose nonnegative elements are exactly the squares. For each scalar
   one natural bound suffices for the entire sequence of searches. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Concise.FieldModel.Mesh
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

def count (F : Type) [Fld F] : Nat → F :=
  Nat.rec (motive := fun _ => F) 𝟘 (fun _ x => x + 𝟙)

def signed (F : Type) [Fld F] : Int → F
  | .ofNat n => count F n
  | .negSucc n => -(count F n.succ)

def Square (x : F) := ∃ y : F, y*y=x

theorem count_add (F : Type) [Fld F] (n m : Nat) :
    count F (n+m) = count F n + count F m := by
  induction m with
  | zero => exact (add0 _).symm
  | succ m ih =>
    change count F (n+m) + 𝟙 = count F n + (count F m + 𝟙)
    rw [ih,addA]

theorem count_mul (F : Type) [Fld F] (n m : Nat) :
    count F (n*m) = count F n * count F m := by
  induction m with
  | zero => exact (mul_zero _).symm
  | succ m ih =>
    change count F (n*m+n) = count F n * (count F m + 𝟙)
    rw [count_add,ih,mulD,mul1]

theorem sq_one : Square (𝟙 : F) := ⟨𝟙,mul1 _⟩
theorem sq_zero : Square (𝟘 : F) := ⟨𝟘,mul_zero _⟩

theorem sq_add (fix : ∀ x : F, x†=x) {x y : F}
    (hx : Square x) (hy : Square y) : Square (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨c,t⟩ := Fld.pyth a b
  rw [fix c,fix a,fix b] at t
  exact ⟨c,t⟩

theorem sq_mul {x y : F} (hx : Square x) (hy : Square y) : Square (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by fring⟩

theorem sq_count (fix : ∀ x : F, x†=x) (n : Nat) : Square (count F n) := by
  induction n with
  | zero => exact sq_zero
  | succ _ ih => exact sq_add fix ih sq_one

theorem count_ne (fix : ∀ x : F, x†=x) (n : Nat) : count F (n+1) ≠ 𝟘 := by
  intro h
  obtain ⟨a,t⟩ := sq_count fix n
  have eq : a*a† + 𝟙*𝟙† = 𝟘 := by rw [fix a,fix 𝟙,mul1,t]; exact h
  exact Fld.one_ne_zero (Fld.aniso a 𝟙 eq).2

/- Scan downwards from cap for the last natural at most x. The proof
   allows cap+1 as the upper bound, including the endpoint. -/
def floorBelow (dec : ∀ x : F, Decidable (Square x)) (x : F) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k p =>
    @ite Nat (Square (x + -count F (k+1))) (dec _) (k+1) p)

theorem floor_bounds (dec : ∀ x : F, Decidable (Square x))
    (total : ∀ x : F, Square x ∨ Square (-x))
    {x : F} (hx : Square x) (cap : Nat) (high : Square (count F (cap+1) + -x)) :
    let p := floorBelow dec x cap
    Square (x + -count F p) ∧ Square (count F (p+1) + -x) := by
  induction cap with
  | zero =>
    refine ⟨?_,high⟩
    change Square (x + -𝟘)
    rw [neg_zero,add0]
    exact hx
  | succ k ih =>
    letI := dec (x + -count F (k+1))
    change let p := if Square (x + -count F (k+1)) then k+1 else floorBelow dec x k
           Square (x + -count F p) ∧ Square (count F (p+1) + -x)
    by_cases h : Square (x + -count F (k+1))
    · rw [if_pos h]
      exact ⟨h,high⟩
    rw [if_neg h]
    have lower := (total (x + -count F (k+1))).resolve_left h
    rw [neg_add_distrib,neg_neg,addC] at lower
    exact ih lower

theorem floor_error (fix : ∀ x : F, x†=x) (dec : ∀ x : F, Decidable (Square x))
    (total : ∀ x : F, Square x ∨ Square (-x))
    {x : F} (hx : Square x) (cap : Nat) (high : Square (count F cap + -x)) :
    let p := floorBelow dec x cap
    Square (𝟙 + -((x + -count F p)*(x + -count F p))) := by
  intro p
  have step : Square (count F (cap+1) + -x) := by
    change Square (count F cap + 𝟙 + -x)
    rw [addC (count F cap), addA]
    exact sq_add fix sq_one high
  obtain ⟨a,b⟩ := floor_bounds dec total hx cap step
  change Square (x + -count F p) at a
  change Square (count F p + 𝟙 + -x) at b
  have eq : (𝟙 + (x + -count F p)) * (count F p + 𝟙 + -x) =
      𝟙 + -((x + -count F p)*(x + -count F p)) := by fring
  exact eq ▸ sq_mul (sq_add fix sq_one a) b

/- One bound for x supplies integer caps for all d*x. The quotient
   uses only ordinary inversion at the positive successor d. -/
theorem nonnegative_mesh (fix : ∀ x : F, x†=x)
    (dec : ∀ x : F, Decidable (Square x)) (total : ∀ x : F, Square x ∨ Square (-x))
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) {x : F} (hx : Square x) :
    ∃ p : Nat → Nat, ∃ u : Nat → F, ∀ n : Nat, let d := count F (n+1);
      d * u n = count F (p n) ∧ Square (𝟙 + -(d*(x + -u n)*(d*(x + -u n)))) := by
  obtain ⟨m,hm⟩ := bound x
  let p := fun n => floorBelow dec (count F (n+1)*x) ((n+1)*m)
  let u := fun n => Fld.inv (count F (n+1)) * count F (p n)
  refine ⟨p,u,?_⟩
  intro n d
  have h : Square (count F ((n+1)*m) + -(d*x)) := by
    rw [count_mul, ← mul_neg]
    exact (mulD d (count F m) (-x)) ▸ sq_mul (sq_count fix (n+1)) hm
  have err := floor_error fix dec total (sq_mul (sq_count fix (n+1)) hx) _ h
  have nz : d ≠ 𝟘 := count_ne fix n
  have num : d * u n = count F (p n) := by
    change d * (Fld.inv d * count F (p n)) = _
    rw [← mulA,mulI nz,one_mul]
  refine ⟨num,?_⟩
  rw [mulD,mul_neg,num]
  exact err

def negIndex : Nat → Int
  | 0 => .ofNat 0
  | n+1 => .negSucc n

theorem negative_signed (F : Type) [Fld F] (n : Nat) :
    signed F (negIndex n) = -(count F n) := by
  cases n with
  | zero => exact neg_zero.symm
  | succ _ => rfl

theorem mesh (fix : ∀ x : F, x†=x)
    (dec : ∀ x : F, Decidable (Square x)) (total : ∀ x : F, Square x ∨ Square (-x))
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) (x : F) :
    ∃ p : Nat → Int, ∃ u : Nat → F, ∀ n : Nat, let d := count F (n+1);
      d * u n = signed F (p n) ∧ Square (𝟙 + -(d*(x + -u n)*(d*(x + -u n)))) := by
  rcases total x with hx|hx
  · obtain ⟨p,u,h⟩ := nonnegative_mesh fix dec total bound hx
    exact ⟨fun n => .ofNat (p n),u,h⟩
  obtain ⟨p,u,h⟩ := nonnegative_mesh fix dec total bound hx
  refine ⟨fun n => negIndex (p n),fun n => -u n,?_⟩
  intro n d
  obtain ⟨num,err⟩ := h n
  refine ⟨?_,?_⟩
  · dsimp only
    rw [mul_neg,num,negative_signed]
  change Square (𝟙 + -(d*(x + - -u n)*(d*(x + - -u n))))
  have eq : d*(x + - -u n)*(d*(x + - -u n)) =
      d*(-x + -u n)*(d*(-x + -u n)) := by fring
  rw [eq]
  exact err

/- Two squared errors at most 1/d² sum to at most 1/d for d ≥ 2. -/
theorem pair_error (fix : ∀ x : F, x†=x) {d x y u v : F} (nz : d ≠ 𝟘)
    (gap : Square (d + -(𝟙 + 𝟙)))
    (a : Square (𝟙 + -(d*(x + -u)*(d*(x + -u)))))
    (b : Square (𝟙 + -(d*(y + -v)*(d*(y + -v))))) :
    Square (Fld.inv d + -((u + -x)*(u + -x) + (v + -y)*(v + -y))) := by
  let e := (u + -x)*(u + -x) + (v + -y)*(v + -y)
  have merged : Square (d + -(d*d*e)) := by
    have eq : (d + -(𝟙 + 𝟙)) + ((𝟙 + -(d*(x + -u)*(d*(x + -u)))) +
        (𝟙 + -(d*(y + -v)*(d*(y + -v))))) = d + -(d*d*e) := by
      unfold e
      fring
    exact eq ▸ sq_add fix gap (sq_add fix a b)
  have scale : (d + -(d*d*e)) * (Fld.inv d * Fld.inv d) = Fld.inv d + -e := by
    calc
      _ = (d * Fld.inv d) * Fld.inv d + -(e * (d * Fld.inv d) * (d * Fld.inv d)) := by fring
      _ = _ := by rw [mulI nz,one_mul,mul1,mul1]
  exact scale ▸ sq_mul merged (show Square (Fld.inv d * Fld.inv d) from ⟨_,rfl⟩)

theorem mesh_pair (fix : ∀ x : F, x†=x)
    (dec : ∀ x : F, Decidable (Square x)) (total : ∀ x : F, Square x ∨ Square (-x))
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) (x y : F) :
    ∃ p q : Nat → Int, ∃ u v : Nat → F, ∀ n : Nat, 0 < n → let d := count F (n+1);
      d * u n = signed F (p n) ∧ d * v n = signed F (q n) ∧
        Square (Fld.inv d + -((u n + -x)*(u n + -x) + (v n + -y)*(v n + -y))) := by
  obtain ⟨p,u,hu⟩ := mesh fix dec total bound x
  obtain ⟨q,v,hv⟩ := mesh fix dec total bound y
  refine ⟨p,q,u,v,?_⟩
  intro n hn d
  obtain ⟨a,b⟩ := hu n
  obtain ⟨c,e⟩ := hv n
  refine ⟨a,c,pair_error fix (count_ne fix n) ?_ b e⟩
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ k =>
    change Square (count F k + 𝟙 + 𝟙 + -(𝟙 + 𝟙))
    rw [addA (count F k) 𝟙 𝟙,addA,addN,add0]
    exact sq_count fix k

#print axioms count
#print axioms signed
#print axioms Square
#print axioms count_add
#print axioms count_mul
#print axioms sq_one
#print axioms sq_zero
#print axioms sq_add
#print axioms sq_mul
#print axioms sq_count
#print axioms count_ne
#print axioms floorBelow
#print axioms floor_bounds
#print axioms floor_error
#print axioms nonnegative_mesh
#print axioms negIndex
#print axioms negative_signed
#print axioms mesh
#print axioms pair_error
#print axioms mesh_pair
end Concise.FieldModel.Mesh
