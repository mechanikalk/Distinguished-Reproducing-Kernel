import NativeReplayEvalTests

/-! Agreement of integer diagrams suffices for all finite term and
tolerance tests. No chart, density or limit hypothesis is used here.
Strict comparison can itself be expressed by a positive numeral gap. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
variable {X : Type} {Q : X → X → Prop} {e f : X}

structure CodeAgreement (Q : X → X → Prop) (e f : X) : Prop where
  le : ∀ n m, PointNatLE Q e f n m ↔ n≤m
  near : ∀ c d n, PointNear Q e f c d n ↔ GaussianCode.Near c d n
  eval : ∀ t c, PointEval Q e f t c ↔ GaussianCode.Eval t c
  positive : ∀ c, PointPositive Q e f c ↔ c.Positive
  encoded : ∀ i c x, PointEncoded Q e f i c x ↔ Encoded Q e f i c x
  tends : ∀ i u x, PointTends Q e f i u x ↔ Tends Q e f i u x

variable (hEq : ∀ u v, IntegerTerm.Equal Q e f u v ↔ u.value=v.value)

include hEq in
private theorem compare_test (z : GaussianCode) (r s d : IntegerTerm) :
    PointCode.Test Q e f z r s d ↔ z.Test r.value s.value d.value := by
  unfold PointCode.Test
  exact and_congr (hEq _ _) (hEq _ _)

include hEq in
private theorem compare_mul (x y z : GaussianCode) :
    PointCode.Mul Q e f x y z ↔ x.Mul y z := by
  unfold PointCode.Mul
  exact compare_test hEq z _ _ _

include hEq in
private theorem compare_eval (t : GaussianTerm) (z : GaussianCode) :
    PointEval Q e f t z ↔ GaussianCode.Eval t z := by
  have hz (x : GaussianCode) : PointCode.Zero Q e f x ↔ x.Zero :=
    compare_test hEq x (.nat 0) (.nat 0) .one
  induction t generalizing z with
  | zero => exact hz z
  | one => exact compare_test hEq z .one (.nat 0) .one
  | imag => exact compare_test hEq z (.nat 0) .one .one
  | neg u ih =>
    exact exists_congr fun x => and_congr (ih x)
      (compare_test hEq z (.neg (.lit x.re)) (.neg (.lit x.im)) (PointCode.den x))
  | add u v ih jh =>
    refine exists_congr fun x => exists_congr fun y => and_congr (ih x) (and_congr (jh y) ?_)
    unfold PointCode.Add
    exact compare_test hEq z _ _ _
  | mul u v ih jh =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (ih x) (and_congr (jh y) (compare_mul hEq x y z))
  | inv u ih =>
    exact exists_congr fun x => and_congr (ih x)
      (and_congr (not_congr (hz x)) (compare_mul hEq x z ⟨1,0,0⟩))

private theorem compare_within
    (enc : ∀ i c x, PointEncoded Q e f i c x ↔ Encoded Q e f i c x) (i x y : X)
    (c : GaussianCode) : PointWithin Q e f i x y c ↔ Within Q e f i x y c :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun r =>
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (enc i c r))))

theorem CodeAgreement.within (h : CodeAgreement Q e f) (i x y : X) (c : GaussianCode) :
    PointWithin Q e f i x y c ↔ Within Q e f i x y c := compare_within h.encoded i x y c

include hEq in
theorem compare_codes
    (hLess : ∀ u v, IntegerTerm.Less Q e f u v ↔ u.value<v.value)
    (hLE : ∀ n m, PointNatLE Q e f n m ↔ n≤m) : CodeAgreement Q e f := by
  have hp (c : GaussianCode) : PointPositive Q e f c ↔ c.Positive :=
    and_congr (hLess (.nat 0) (.lit c.re)) (hEq (.lit c.im) (.nat 0))
  have he (i : X) (c : GaussianCode) (x : X) : PointEncoded Q e f i c x ↔ Encoded Q e f i c x :=
    exists_congr fun t => and_congr (compare_eval hEq t c) Iff.rfl
  refine ⟨hLE,?_,compare_eval hEq,hp,he,?_⟩
  · intro c d n
    unfold PointNear
    exact hLess _ _
  · intro i u x
    constructor
    · intro h c hc
      obtain ⟨N,hN⟩ := h c ((hp c).mpr hc)
      exact ⟨N,fun n hn => (hN n ((hLE N n).mpr hn)).imp id (compare_within he _ _ _ _).mp⟩
    · intro h c hc
      obtain ⟨N,hN⟩ := h c ((hp c).mp hc)
      exact ⟨N,fun n hn => (hN n ((hLE N n).mp hn)).imp id (compare_within he _ _ _ _).mpr⟩

/-- Reading a strict gap only asks whether some positive numeral can
be added to the smaller term to give the same result as the larger. -/
theorem less_gap (Q : X → X → Prop) (e f : X) (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔
      ∃ n, IntegerTerm.Equal Q e f (.add u (.nat (Nat.succ n))) v := by
  constructor
  · rintro ⟨x,hx,y,hy,n,z,hz,hp⟩
    exact ⟨n,y,⟨x,hx,z,hz,hp⟩,hy⟩
  · rintro ⟨n,y,⟨x,hx,z,hz,hp⟩,hy⟩
    exact ⟨x,hx,y,hy,n,z,hz,hp⟩

include hEq

theorem less_from_equal (u v : IntegerTerm) : IntegerTerm.Less Q e f u v ↔ u.value<v.value := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (less_gap _ _ _ _ _).mp h
    exact Int.lt.intro (n:=n) ((hEq _ _).mp hn)
  · intro h
    obtain ⟨n,hn⟩ := Int.lt.dest h
    exact (less_gap _ _ _ _ _).mpr ⟨n,(hEq _ _).mpr hn⟩

theorem le_from_equal (n m : Nat) : PointNatLE Q e f n m ↔ n≤m := by
  have h₁ := (hEq (.nat n) (.nat m)).trans Int.ofNat_inj
  have h₂ := (less_from_equal hEq (.nat n) (.nat m)).trans Int.ofNat_lt
  constructor
  · rintro ⟨x,hx,y,hy,he|hl⟩
    · subst y
      exact Nat.le_of_eq (h₁.mp ⟨x,hx,hy⟩)
    · exact Nat.le_of_lt (h₂.mp ⟨x,hx,y,hy,hl⟩)
  · intro h
    rcases Nat.eq_or_lt_of_le h with he|hl
    · obtain ⟨x,hx,hy⟩ := h₁.mpr he
      exact ⟨x,hx,x,hy,.inl rfl⟩
    · obtain ⟨x,hx,y,hy,hg⟩ := h₂.mpr hl
      exact ⟨x,hx,y,hy,.inr hg⟩

theorem compare_from_equal : CodeAgreement Q e f :=
  compare_codes hEq (less_from_equal hEq) (le_from_equal hEq)

#print axioms CodeAgreement
#print axioms compare_codes
#print axioms less_gap
#print axioms less_from_equal
#print axioms le_from_equal
#print axioms compare_from_equal
end Concise.NativeIncidenceDiagram
