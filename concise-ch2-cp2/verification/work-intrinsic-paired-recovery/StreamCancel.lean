import StreamSquare

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionLimit
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open SectionBalance
variable {F : Type} [Fld F] {a b t u v : F} {f g : Nat → F}

/-- If a has squared norm at least 4v and squared distance at most v
    from b, then b has squared norm at least v. -/
theorem near_cutoff (large : Cone (a*a† + -u)) (eq : two*(v+v)=u)
    (close : NearSq a b v) : Cone (b*b† + -v) := by
  have h := sum_slack (a:=a + -b) (b:=b) (u:=v) (v:=b*b†) close (cone_diff _)
  rw [show a + -b + b=a by fring] at h
  apply cone_divide cone_two two_ne
  rw [show two*(b*b† + -v) = two*(v+b*b†) + -u by rw [←eq]; fring]
  exact cone_chain h large

/-- For each tolerance, a single comparison at a sufficiently late index
    gives either a small tail or a uniform positive lower bound. -/
theorem tail_dichotomy (signs : ∀ x : F, x†=x → Cone x ∨ Cone (-x))
    (hg : JointTail g g) (ht : Cone t) (nt : t≠𝟘) :
    (∃ n : Nat, ∀ i, n ≤ i → NearSq (g i) 𝟘 t) ∨
    (∃ (v : F) (n : Nat), Cone v ∧ v≠𝟘 ∧ ∀ i, n ≤ i → Cone (g i*(g i)† + -v)) := by
  obtain ⟨u,hu,nu,tu⟩ := split_tolerance ht nt
  obtain ⟨v,hv,nv,uv⟩ := split_tolerance hu nu
  obtain ⟨n,h⟩ := hg v hv nv
  have fixed : (u + -(g n*(g n)†))†=u + -(g n*(g n)†) := by
    rw [cjA,cjN,cone_fixed hu,cone_fixed (show Cone (g n*(g n)†) from ⟨_,rfl⟩)]
  rcases signs _ fixed with small|large
  · refine Or.inl ⟨n,?_⟩
    have step : Cone (u + -v) := by
      rw [←uv,show two*(v+v) + -v = v+(v+v) by fring [two]]
      exact cone_join hv (cone_join hv hv)
    intro i hi
    have close : NearSq (g i) (g n) u := cone_chain step (h i n hi (Nat.le_refl n))
    have base : NearSq (g n) 𝟘 u := by
      unfold NearSq
      rw [neg_zero,add0]
      exact small
    exact add_separations close base (by fring) tu
  rw [show -(u + -(g n*(g n)†)) = g n*(g n)† + -u by fring] at large
  exact Or.inr ⟨v,n,hv,nv,fun i hi => near_cutoff large uv (h n i (Nat.le_refl n) hi)⟩

/-- A uniform positive lower bound lets us cancel the second factor
    directly on squared norms, without a Cauchy hypothesis on the first. -/
theorem tail_guarded (prod : JointTail (fun n => f n*g n) (fun _ => 𝟘))
    (hv : Cone v) (nv : v≠𝟘) {n : Nat}
    (bound : ∀ i, n ≤ i → Cone (g i*(g i)† + -v)) :
    JointTail f (fun _ => 𝟘) := by
  intro t ht nt
  obtain ⟨m,h⟩ := prod (v*t) (cone_prod hv ht) (mul_ne nv nt)
  refine ⟨m+n,?_⟩
  intro i _ hi _
  have mi := Nat.le_trans (Nat.le_add_right m n) hi
  have ni := Nat.le_trans (Nat.le_add_left n m) hi
  have near : NearSq (f i*g i) 𝟘 (v*t) := h i i mi mi
  change NearSq (f i) 𝟘 t
  unfold NearSq at *
  rw [neg_zero,add0] at near ⊢
  apply cone_divide hv nv
  rw [mulD,mul_neg]
  apply cone_chain near
  rw [show (f i*g i)*(f i*g i)† + -(v*(f i*(f i)†)) =
    (f i*(f i)†)*(g i*(g i)† + -v) by fring]
  exact cone_prod ⟨_,rfl⟩ (bound i ni)

theorem tail_cancel (signs : ∀ x : F, x†=x → Cone x ∨ Cone (-x))
    (hg : JointTail g g) (prod : JointTail (fun n => f n*g n) (fun _ => 𝟘))
    (live : ¬ JointTail f (fun _ => 𝟘)) : JointTail g (fun _ => 𝟘) := by
  intro t ht nt
  rcases tail_dichotomy signs hg ht nt with ⟨n,small⟩|⟨v,n,hv,nv,bound⟩
  · exact ⟨n,fun i _ hi _ => small i hi⟩
  exact (live (tail_guarded prod hv nv bound)).elim

#print axioms near_cutoff
#print axioms tail_dichotomy
#print axioms tail_guarded
#print axioms tail_cancel
end Concise.FieldModel.SectionLimit
