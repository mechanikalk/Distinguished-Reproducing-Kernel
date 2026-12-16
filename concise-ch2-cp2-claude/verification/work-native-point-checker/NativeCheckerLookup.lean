import NativeCheckerLanguage

/-! A successful lookup counts the rows traversed by the successor
drawing. Positive marks exclude a return to zero, and cancellation
makes that count unique. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Numeral)
open NativeClosureProof (Table)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

private theorem index_unique (h : Three Q e f i) {k n : Nat} {x : X}
    (hk : Numeral Q e f k x) (hn : Numeral Q e f n x) : k=n := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun a => ∀ {b y}, Numeral Q e f a y →
    Numeral Q e f b y → a=b) ?_ ?_ k hk hn
  · intro b y hy
    refine Nat.rec (motive := fun j => Numeral Q e f j y → 0=j)
      (fun _ => rfl) ?_ b
    exact fun j _ g => False.elim (h.mark_nonzero ⟨j,g⟩ hy)
  · intro a ih b y hy
    refine Nat.rec (motive := fun j => Numeral Q e f j y → a.succ=j)
      (fun g => False.elim (h.mark_nonzero ⟨a,hy⟩ g)) ?_ b
    intro j _ g
    obtain ⟨_,u,add⟩ := hy
    obtain ⟨_,v,sum⟩ := g
    obtain rfl := p.cancel ho (p.commute ho add) (p.commute ho sum)
    exact congrArg Nat.succ (ih u v)

theorem locate_numeral {U : Program X} {x : X} {s : Step X}
    (g : Locate Q e f U x s) : ∃ n, Numeral Q e f n x := by
  induction U generalizing x with
  | nil => exact False.elim g
  | cons _ _ ih =>
    rcases g with ⟨ho,_⟩|⟨y,add,lk⟩
    · exact ⟨0,ho⟩
    · obtain ⟨k,hk⟩ := ih lk
      exact ⟨k.succ,y,hk,add⟩

private theorem locate_count {T : Table} {U : Program X} {x : X} {s : Step X}
    (enc : Encoded Q e f T U) (g : Locate Q e f U x s) :
    ∃ k, Numeral Q e f k x ∧ ∃ r, LocalCheck.fetch T k=some r ∧ Line Q e f r s := by
  unfold Encoded at enc
  induction enc generalizing x with
  | nil => exact False.elim g
  | @cons r a t u line _ ih =>
    rcases g with ⟨ho,rfl⟩|⟨y,add,lk⟩
    · exact ⟨0,ho,r,rfl,line⟩
    · obtain ⟨k,hk,w,eq,hw⟩ := ih lk
      exact ⟨k.succ,⟨y,hk,add⟩,w,eq,hw⟩

private theorem point_unique (h : Three Q e f i) {k : Nat} {x y : X}
    (hx : Numeral Q e f k x) (hy : Numeral Q e f k y) : x=y := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine Nat.rec (motive := fun n => ∀ {a b}, Numeral Q e f n a →
    Numeral Q e f n b → a=b) (fun u v => p.zero_unique u v) ?_ k hx hy
  rintro _ ih _ _ ⟨_,u,add⟩ ⟨_,v,sum⟩
  exact p.single ho (ih u v ▸ add) sum

private theorem list_unique (h : Three Q e f i) {ks : List Nat} {xs ys : List X}
    (hx : Coded Q e f ks xs) (hy : Coded Q e f ks ys) : xs=ys := by
  unfold Coded at hx hy
  induction hx generalizing ys with
  | nil => cases hy; rfl
  | cons hx _ ih =>
    cases hy with
    | cons hy tail =>
      obtain rfl := point_unique h hx hy
      obtain rfl := ih tail
      rfl

private theorem line_unique (h : Three Q e f i) {r : NativeClosureProof.Rule} {a s : Step X}
    (ha : Line Q e f r a) (hs : Line Q e f r s) : a=s := by
  cases a; cases s
  obtain rfl := list_unique h ha.1 hs.1
  obtain rfl := point_unique h ha.2 hs.2
  rfl

private theorem locate_of_fetch (h : Three Q e f i) {T : Table} {U : Program X} {k : Nat} {x : X} {s : Step X}
    (enc : Encoded Q e f T U) (hx : Numeral Q e f k x)
    (ok : ∃ r, LocalCheck.fetch T k=some r ∧ Line Q e f r s) : Locate Q e f U x s := by
  unfold Encoded at enc
  induction enc generalizing k x with
  | nil =>
    obtain ⟨r,g,_⟩ := ok
    change none=some r at g
    cases g
  | @cons r a t u line _ ih =>
    revert hx ok
    refine Nat.rec (motive := fun j => Numeral Q e f j x →
      (∃ w, LocalCheck.fetch (r::t) j=some w ∧ Line Q e f w s) →
      Locate Q e f (a::u) x s) ?_ ?_ k
    · rintro hx ⟨w,eq,g⟩
      obtain rfl := Option.some.inj (show some r=some w from eq)
      exact .inl ⟨hx,line_unique h line g⟩
    · rintro j _ ⟨y,hy,add⟩ g
      exact .inr ⟨y,add,ih hy g⟩

theorem locate_iff (h : Three Q e f i) {T : Table} {U : Program X} {k : Nat}
    {x : X} {s : Step X} (enc : Encoded Q e f T U) (hx : Numeral Q e f k x) :
    Locate Q e f U x s ↔ ∃ r, LocalCheck.fetch T k=some r ∧ Line Q e f r s := by
  refine ⟨fun g => ?_,locate_of_fetch h enc hx⟩
  obtain ⟨n,hn,ok⟩ := locate_count enc g
  exact index_unique h hn hx ▸ ok

#print axioms index_unique
#print axioms locate_numeral
#print axioms locate_count
#print axioms point_unique
#print axioms list_unique
#print axioms line_unique
#print axioms locate_of_fetch
#print axioms locate_iff
end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
