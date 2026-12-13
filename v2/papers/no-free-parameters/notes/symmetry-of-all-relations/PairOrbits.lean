import Six

/-! Ordered-pair orbits classify all invariant binary facts. For arbitrary
arity all pairwise comparisons of a tuple determine its orbit in this model. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest.Six
open Col

private def swap {A : Type} [DecidableEq A] (a b x : A) :=
  if x=a then b else if x=b then a else x

private theorem swap_twice {A : Type} [DecidableEq A] (a b x : A) :
    swap a b (swap a b x) = x := by
  by_cases h : x=a
  · subst x
    by_cases p : b=a
    · subst b; simp [swap]
    · simp [swap,p]
  · by_cases k : x=b
    · subst x; simp [swap,h]
    · simp [swap,h,k]

private theorem swap_hit {A : Type} [DecidableEq A] (a b : A) : swap a b a = b := by
  simp [swap]

private theorem map_two {A : Type} [DecidableEq A] {x y z w : A}
    (eq : x=y ↔ z=w) : ∃ g, Perm g ∧ g x = z ∧ g y = w := by
  let u := swap x z
  have p : Perm u := perm_of_twice (swap_twice x z)
  have hx : u x = z := swap_hit _ _
  let v := swap (u y) w
  have q : Perm v := perm_of_twice (swap_twice (u y) w)
  have hz : v z = z := by
    by_cases h : z=w
    · unfold v
      rw [h,← eq.mpr h,hx,h]
      exact swap_hit _ _
    · have ne : z ≠ u y := fun m => h (eq.mp (p.inj (hx.trans m)))
      simp [v,swap,ne,h]
  refine ⟨fun t => v (u t),⟨fun h => p.inj (q.inj h),?_⟩,(congrArg v hx).trans hz,swap_hit _ _⟩
  intro b
  obtain ⟨d,rfl⟩ := q.onto b
  obtain ⟨a,rfl⟩ := p.onto d
  exact ⟨a,rfl⟩

private theorem preserve_eq {A : Type} [DecidableEq A] {u : A → A} (p : Perm u) (x y : A) :
    decide (u x = u y) = decide (x=y) := by
  cases decEq x y with
  | isTrue h => exact (decide_eq_true (congrArg u h)).trans (decide_eq_true h).symm
  | isFalse h =>
    exact (decide_eq_false (fun he => h (p.inj he))).trans (decide_eq_false h).symm

private theorem read_eq {p q : Prop} [Decidable p] [Decidable q]
    (h : decide p = decide q) : p ↔ q :=
  ⟨fun u => of_decide_eq_true (h.symm.trans (decide_eq_true u)),
   fun u => of_decide_eq_true (h.trans (decide_eq_true u))⟩

private theorem combine {u : Bool → Bool} {v : Col → Col} (p : Perm u) (q : Perm v) :
    let g := fun x : Pt => (u x.1,v x.2)
    Perm g ∧ law g := by
  refine ⟨⟨fun h => Prod.ext (p.inj (congrArg Prod.fst h)) (q.inj (congrArg Prod.snd h)),?_⟩,
    fun _ _ => ⟨preserve_eq p _ _,preserve_eq q _ _⟩⟩
  rintro ⟨s,k⟩
  obtain ⟨x,rfl⟩ := p.onto s
  obtain ⟨y,rfl⟩ := q.onto k
  exact ⟨(x,y),rfl⟩

theorem orbit_types (x y z w : Pt) :
    (side x y = side z w ∧ column x y = column z w) ↔
      ∃ g, Perm g ∧ law g ∧ g x = z ∧ g y = w := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨u,p,ux,uy⟩ := map_two (read_eq s)
    obtain ⟨v,q,vx,vy⟩ := map_two (read_eq t)
    exact ⟨_,(combine p q).1,(combine p q).2,Prod.ext ux vx,Prod.ext uy vy⟩
  · rintro ⟨g,_,h,rfl,rfl⟩
    exact ⟨(h x y).1.symm,(h x y).2.symm⟩

theorem pair_complete : PairComplete law K := by
  intro x y z w
  rw [← orbit_types]
  exact ⟨decode,fun h => by unfold K; rw [h.1,h.2]⟩

/-- There are no missing binary tests, even if we close the language
under every relation invariant under the independently specified group. -/
theorem all_binary (R : Pt → Pt → Prop)
    (h : ∀ u, Perm u → law u → ∀ x y, R x y ↔ R (u x) (u y)) :
    ∃ test : Rat → Prop, ∀ x y, R x y ↔ test (K x y) :=
  binary_factors pair_complete R h

theorem bool_extend {I : Type} (x y : I → Bool)
    (eq : ∀ i j, x i=x j ↔ y i=y j) :
    ∃ u, Perm u ∧ ∀ i, u (x i) = y i := by
  by_cases h : Nonempty I
  · obtain ⟨i⟩ := h
    let u := swap (x i) (y i)
    have p : Perm u := perm_of_twice (swap_twice _ _)
    refine ⟨u,p,fun j => ?_⟩
    have hi : u (x i) = y i := swap_hit _ _
    by_cases same : x i=x j
    · exact (congrArg u same.symm).trans (hi.trans ((eq i j).mp same))
    · have a : y i ≠ u (x j) := fun hh => same (p.inj (hi.trans hh))
      have b : y i ≠ y j := fun hh => same ((eq i j).mpr hh)
      have other (v w r : Bool) : v≠w → v≠r → w=r := by
        cases v <;> cases w <;> cases r <;> decide
      exact other _ _ _ a b
  · exact ⟨id,perm_of_twice (fun _ => rfl),fun i => False.elim (h ⟨i⟩)⟩

private theorem col_extend {I : Type} (x y : I → Col)
    (eq : ∀ i j, x i=x j ↔ y i=y j) :
    ∃ v, Perm v ∧ ∀ i, v (x i) = y i := by
  by_cases diff : ∃ i j, x i ≠ x j
  · obtain ⟨i,j,ne⟩ := diff
    obtain ⟨v,p,hi,hj⟩ := map_two (eq i j)
    refine ⟨v,p,fun k => ?_⟩
    by_cases a : x i=x k
    · exact (congrArg v a.symm).trans (hi.trans ((eq i k).mp a))
    by_cases b : x j=x k
    · exact (congrArg v b.symm).trans (hj.trans ((eq j k).mp b))
    have unique {r s t u : Col} : r≠s → r≠t → r≠u → s≠t → s≠u → t=u := by
      cases r <;> cases s <;> cases t <;> cases u <;> decide
    exact unique (r:=y i) (s:=y j) (fun h => ne ((eq i j).mpr h))
      (fun h => a (p.inj (hi.trans h))) (fun h => a ((eq i k).mpr h))
      (fun h => b (p.inj (hj.trans h))) (fun h => b ((eq j k).mpr h))
  · by_cases h : Nonempty I
    · obtain ⟨i⟩ := h
      obtain ⟨v,p,hi,_⟩ := map_two (eq i i)
      refine ⟨v,p,fun j => ?_⟩
      have same : x i=x j := by
        by_cases e : x i=x j
        · exact e
        · exact False.elim (diff ⟨i,j,e⟩)
      exact (congrArg v same.symm).trans (hi.trans ((eq i j).mp same))
    · exact ⟨id,perm_of_twice (fun _ => rfl),fun i => False.elim (h ⟨i⟩)⟩

def table {I : Type} (x : I → Pt) (i j : I) := K (x i) (x j)

/-- The same single symmetry works for the *whole* tuple. No restriction
on its length, no injectivity requirement on its entries. -/
theorem tuple_orbits {I : Type} (x y : I → Pt) :
    (∀ i j, table x i j = table y i j) ↔
    ∃ g, Perm g ∧ law g ∧ ∀ i, g (x i) = y i := by
  constructor
  · intro h
    obtain ⟨u,p,hu⟩ := bool_extend (fun i => (x i).1) (fun i => (y i).1)
      (fun i j => read_eq (decode (h i j)).1)
    obtain ⟨v,q,hv⟩ := col_extend (fun i => (x i).2) (fun i => (y i).2)
      (fun i j => read_eq (decode (h i j)).2)
    exact ⟨_,(combine p q).1,(combine p q).2,fun i => Prod.ext (hu i) (hv i)⟩
  · rintro ⟨g,_,l,m⟩ i j
    unfold table
    rw [← m i,← m j]
    exact ((exact_law g).mp l _ _).symm

/-- Every invariant, at any arity, is a predicate of the pair table.
This is a statement of determination, not a decidability assertion. -/
theorem complete_tuples : CompleteTuples law K := fun _ x y => tuple_orbits x y

theorem all_arities {I : Type} (R : (I → Pt) → Prop) :
    Invariant law R ↔ ∃ test : (I → I → Rat) → Prop, ∀ x, R x ↔ test (table x) :=
  arbitrary_arity complete_tuples R

private def otherSwap : Col → Col → Col
  | a => swap b c
  | b => swap a c
  | c => swap a b

private theorem swap_fixed : ∀ i j, otherSwap i j = j ↔ i = j := by
  intro i j
  cases i <;> cases j <;> decide

private theorem swap_perm (i : Col) : Perm (otherSwap i) := by
  apply perm_of_twice
  intro j
  cases i <;> cases j <;> rfl

/-- This rules out an externally chosen move. Even without the numerical
negative entry, the symmetry group singles out one nonidentity equivariant map. -/
theorem central_unique (u : Pt → Pt)
    (comm : ∀ g, Perm g → law g → ∀ x, u (g x) = g (u x))
    (moves : ∃ x, u x ≠ x) : ∀ x, u x = turn x := by
  obtain ⟨x,hx⟩ := moves
  have c := combine (perm_of_twice (j:=@id Bool) (fun _ => rfl)) (swap_perm x.2)
  let g := fun z : Pt => (z.1,otherSwap x.2 z.2)
  have gx : g x = x := Prod.ext rfl ((swap_fixed _ _).mpr rfl)
  have gu : g (u x) = u x := (comm g c.1 c.2 x).symm.trans (congrArg u gx)
  have col : x.2 = (u x).2 := (swap_fixed _ _).mp (congrArg Prod.snd gu)
  have ne : (u x).1 ≠ x.1 := fun h => hx (Prod.ext h col.symm)
  have ux : u x = turn x := Prod.ext (Bool.not_eq.mpr (Ne.symm ne)).symm col.symm
  intro y
  have diag : ∀ z, K z z = 1/2 := by
    rintro ⟨s,i⟩
    cases s <;> cases i <;> rfl
  obtain ⟨v,p,l,h,_⟩ := (pair_complete x x y y).mp ((diag _).trans (diag _).symm)
  rw [← h,comm v p l,ux,natural v l]

#print axioms pair_complete
#print axioms all_binary
#print axioms tuple_orbits
#print axioms all_arities
#print axioms central_unique
end Concise.NativeIncidenceDiagram.SymmetryTest.Six
