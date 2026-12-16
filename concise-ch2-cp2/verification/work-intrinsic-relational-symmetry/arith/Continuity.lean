namespace Concise.Front

universe u_1 u_2

section
variable {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
         {R : Type u_2} [Ring R] {v : R → F} [IsAbsoluteValue v]

theorem tailBound (f : CauSeq R v) {ε : F} (p : 0<ε) :
    ∃ M : F, 0 < M ∧ ∃ i : Nat, ∀ n, i ≤ n → v (f n) ≤ M := by
  obtain ⟨i,hi⟩ := f.2 ε p
  have h := weak (le_refl ε) (IsAbsoluteValue.abv_nonneg v (f i))
  rw [add_zero] at h
  refine ⟨ε+v (f i),lt_of_lt_of_le p h,i,fun n hn => ?_⟩
  have a := IsAbsoluteValue.abv_add v (f n - f i) (f i)
  rw [sub_add_cancel] at a
  exact le_trans a (weak (le_of_lt (hi n hn)) (le_refl _))

theorem scaledRadius {M ε : F} (a : 0<M) (b : 0<ε) :
    ∃ r : F, 0 < r ∧ M*r=ε := by
  obtain ⟨j,h⟩ : ∃ x : F, M*x=1 := ⟨_,Field.mul_inv_cancel _ (ne_of_gt a)⟩
  let r := j * ε
  have e : M*r = ε := by
    unfold r; rw [← mul_assoc,h,one_mul]
  refine ⟨r,lt_of_not_ge ?_,e⟩
  intro bad
  have t : M*r ≤ M*0 := by
    by_cases z : r=0
    · rw [z]
    exact le_of_lt (mul_lt_mul_of_pos_left (lt_of_le_of_ne bad z) a)
  rw [e,mul_zero] at t
  exact not_lt_of_ge t b

theorem smallFactor {x y M r ε : F} (hx : x ≤ M) (pm : 0<M)
    (py : 0 ≤ y) (hy : y<r) (eq : M*r=ε) : x*y < ε := by
  have k := mul_lt_mul_of_pos_left hy pm
  rw [eq] at k
  apply lt_of_le_of_lt _ k
  by_cases e : y=0
  · apply le_of_eq; rw [e,mul_zero,mul_zero]
  by_cases f : x=M
  · exact le_of_eq (congrArg (fun z => z*y) f)
  exact le_of_lt (mul_lt_mul_of_pos_right (lt_of_le_of_ne hx f) (lt_of_le_of_ne py (Ne.symm e)))

theorem closeProduct {x y a b : R} {M N r s δ ε : F} (m : 0<M) (n : 0<N)
    (t : δ+δ=ε) (p : M*r=δ) (q : N*s=δ)
    (u : v x ≤ M) (w : v b ≤ N) (h : v (x-a)<s) (k : v (y-b)<r) : v (x*y-a*b)<ε := by
  have e : x*y-a*b = x*(y-b)+(x-a)*b := by
    rw [mul_sub,sub_mul,sub_add_sub_cancel]
  rw [e]
  apply closeSum v t
  · rw [IsAbsoluteValue.abv_mul v]
    exact smallFactor u m (IsAbsoluteValue.abv_nonneg v _) k p
  · rw [IsAbsoluteValue.abv_mul v,mul_comm]
    exact smallFactor w n (IsAbsoluteValue.abv_nonneg v _) h q

theorem cutoff (i j l m : Nat) :
    ∃ b : Nat, ∀ k, b ≤ k → i ≤ k ∧ j ≤ k ∧ l ≤ k ∧ m ≤ k := by
  refine ⟨i+j+(l+m),fun k h => ?_⟩
  have a := Nat.le_trans (Nat.le_add_right (i+j) (l+m)) h
  have b := Nat.le_trans (Nat.le_add_left (l+m) (i+j)) h
  exact ⟨Nat.le_trans (Nat.le_add_right i j) a,Nat.le_trans (Nat.le_add_left j i) a,
    Nat.le_trans (Nat.le_add_right l m) b,Nat.le_trans (Nat.le_add_left m l) b⟩

end

theorem productCauchy : oldType% CauSeq.instMul._proof_1 := by
  intro F R f₁ f₂ f₃ z v iv a b ε h
  obtain ⟨δ,d,t⟩ := splitRadius h
  obtain ⟨M,m,i,u⟩ := tailBound a h
  obtain ⟨N,n,j,w⟩ := tailBound b h
  obtain ⟨r,pr,p⟩ := scaledRadius m d
  obtain ⟨s,ps,q⟩ := scaledRadius n d
  obtain ⟨l,f⟩ := pairClose a.2 ps
  obtain ⟨k,g⟩ := pairClose b.2 pr
  obtain ⟨c,vv⟩ := cutoff i j l k
  obtain ⟨_,b₁,b₂,b₃⟩ := vv c (Nat.le_refl _)
  refine ⟨c,fun y hy => ?_⟩
  obtain ⟨a₁,_,a₂,a₃⟩ := vv y hy
  exact closeProduct m n t p q (u y a₁) (w c b₁) (f y a₂ c b₂) (g y a₃ c b₃)

theorem productEquiv : oldType% CauSeq.mul_equiv_mul := by
  intro F R f₁ f₂ f₃ z v iv a A b B e k ε h
  obtain ⟨δ,d,t⟩ := splitRadius h
  obtain ⟨M,m,i,u⟩ := tailBound a h
  obtain ⟨N,n,j,w⟩ := tailBound B h
  obtain ⟨r,pr,p⟩ := scaledRadius m d
  obtain ⟨s,ps,q⟩ := scaledRadius n d
  obtain ⟨l,f⟩ := e s ps
  obtain ⟨k,g⟩ := k r pr
  obtain ⟨c,vv⟩ := cutoff i j l k
  refine ⟨c,fun y hy => ?_⟩
  obtain ⟨a₁,b₁,a₂,b₂⟩ := vv y hy
  exact closeProduct m n t p q (u y a₁) (w y b₁) (f y a₂) (g y b₂)

end Concise.Front
