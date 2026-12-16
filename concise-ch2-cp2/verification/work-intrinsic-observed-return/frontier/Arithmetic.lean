namespace Concise.Front
open ConstructiveRoundtrip (division_decomposition)

theorem cancel {a b c : Nat} (e : a+b = a+c) : b = c := by
  rw [Nat.add_comm a b,Nat.add_comm a c] at e
  induction a with
  | zero => exact e
  | succ a ih => exact ih (Nat.succ.inj e)

theorem extend {a b : Nat} (h : a ≤ b) : ∃ c, b = a+c := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨c,e⟩ := ih
    exact ⟨c+1,congrArg Nat.succ e⟩

theorem times {a b : Nat} (h : a ∣ b) (k : Nat) : a ∣ b*k := by
  obtain ⟨t,e⟩ := h
  refine ⟨t*k,?_⟩
  rw [e]
  clear e
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Nat.mul_succ t,ih,Nat.mul_add]

theorem euclidDvd : oldType% Nat.gcd_dvd := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero =>
      rw [zeroGcd]
      exact ⟨⟨0,rfl⟩,⟨1,(Nat.mul_one _).symm⟩⟩
    | succ a =>
      have p := Nat.succ_pos a
      rw [succGcd]
      have h := ih _ (Nat.mod_lt b p) (a+1)
      obtain ⟨r,u⟩ := times h.2 (b/(a+1))
      obtain ⟨s,v⟩ := h.1
      refine ⟨h.2, r+s, ?_⟩
      rw [Nat.mul_add,← u,← v]
      exact (division_decomposition b _ p).symm

theorem greatest : oldType% Nat.dvd_gcd := by
  intro g a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h k
    cases a with
    | zero => rw [zeroGcd]; exact k
    | succ a =>
      have p := Nat.succ_pos a
      rw [succGcd]
      refine ih _ (Nat.mod_lt b p) ?_ h
      obtain ⟨s,e⟩ := k
      obtain ⟨r,t⟩ := times h (b/(a+1))
      have u := division_decomposition b _ p
      rw [t] at u
      have gp : 0 < g := by
        obtain ⟨z,hz⟩ := h
        cases g with
        | zero => rw [Nat.zero_mul] at hz; exact False.elim (successor a hz)
        | succ _ => exact Nat.succ_pos _
      have le : g*r ≤ g*s := by rw [← e, ← u]; exact Nat.le_add_right _ _
      obtain ⟨w,hw⟩ := extend (Nat.le_of_mul_le_mul_left le gp)
      refine ⟨w,cancel (a := g*r) ?_⟩
      rw [u,← Nat.mul_add,← hw,e]

theorem dvdBound {a b : Nat} (p : 0 < b) (h : a ∣ b) : a ≤ b := by
  obtain ⟨x,e⟩ := h
  rw [e] at p ⊢
  cases x with
  | zero => exact False.elim (Nat.lt_irrefl 0 p)
  | succ x => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem flipGcd : oldType% Nat.gcd_comm := by
  intro a b
  have pos (x y : Nat) (p : 0 < x) : 0 < Nat.gcd x y := by
    obtain ⟨u,e⟩ := (euclidDvd x y).1
    cases h : Nat.gcd x y with
    | zero => rw [h,Nat.zero_mul] at e; rw [e] at p; exact False.elim (Nat.lt_irrefl 0 p)
    | succ _ => exact Nat.succ_pos _
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [zeroGcd,succGcd]; exact (zeroGcd _).symm
  | succ a =>
    cases b with
    | zero => rw [zeroGcd,succGcd]; exact zeroGcd _
    | succ b =>
      have x := euclidDvd (a+1) (b+1)
      have y := euclidDvd (b+1) (a+1)
      exact Nat.le_antisymm
        (dvdBound (pos _ _ (Nat.succ_pos _)) (greatest x.2 x.1))
        (dvdBound (pos _ _ (Nat.succ_pos _)) (greatest y.2 y.1))

theorem divDvd {a b : Nat} (p : 0 < b) (h : a ∣ b) : 0 < b/a := by
  have ap : 0 < a := by
    obtain ⟨z,hz⟩ := h
    cases a with
    | zero => rw [Nat.zero_mul] at hz; rw [hz] at p; exact False.elim (Nat.lt_irrefl 0 p)
    | succ _ => exact Nat.succ_pos _
  have le := dvdBound p h
  cases e : b/a with
  | succ _ => exact Nat.succ_pos _
  | zero =>
    have u := division_decomposition b a ap
    rw [e,Nat.mul_zero,Nat.zero_add] at u
    have f := Nat.mod_lt b ap
    rw [u] at f
    exact False.elim (Nat.not_lt_of_ge le f)

theorem divPosL : oldType% Nat.div_gcd_pos_of_pos_left :=
  fun b h => divDvd h (euclidDvd _ b).1

theorem divPosR : oldType% Nat.div_gcd_pos_of_pos_right :=
  fun a h => divDvd h (euclidDvd a _).2

theorem divUnit : oldType% Nat.div_one := by
  intro n
  have e := division_decomposition n 1 (Nat.succ_pos _)
  rw [Nat.one_mul,Nat.mod_one] at e
  exact e

theorem edivUnit : oldType% Int.ediv_one := by
  intro a
  cases a with
  | ofNat a => exact congrArg Int.ofNat (divUnit a)
  | negSucc a => exact congrArg Int.negSucc (divUnit a)

theorem ratDivides : oldType% Rat.normalize.dvd_num := by
  intro num den g e
  obtain ⟨u,h⟩ := (euclidDvd num.natAbs den).1
  rw [← e] at h
  cases num with
  | ofNat a => exact ⟨Int.ofNat u,congrArg Int.ofNat h⟩
  | negSucc a =>
    refine ⟨-Int.ofNat u,?_⟩
    change a.succ = g*u at h
    cases u with
    | zero => exact False.elim (successor a h)
    | succ u =>
      change Int.negOfNat (a+1) = Int.negOfNat (g*(u+1))
      exact congrArg Int.negOfNat h

theorem negative : oldType% Rat.inv._proof_1 := by
  intro a h e
  cases g : a.num with
  | ofNat i =>
    rw [g] at h e
    change i = 0 at e
    rw [e] at h
    exact (by decide : ¬ (0:Int) < 0) h
  | negSucc i => rw [g] at e; exact successor i e

theorem positive : oldType% Rat.inv._proof_3 := by
  intro a h e
  cases g : a.num with
  | ofNat i =>
    rw [g] at h e
    change i = 0 at e
    rw [e] at h
    exact (by decide : ¬ (0:Int) < 0) h
  | negSucc i => rw [g] at e; exact successor i e

theorem powerDen : oldType% Rat.pow._proof_1 :=
  fun q n => Nat.ne_of_gt (Nat.pow_pos q.den_pos)

end Concise.Front

namespace Concise.Front
open ConstructiveRoundtrip (division_decomposition)

theorem tight (n d : Nat) (p : 0 < d) :
    d*(n/d) ≤ n ∧ n < d*((n/d)+1) := by
  have e := division_decomposition n d p
  constructor
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e)
  rw [Nat.mul_succ]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) (Nat.add_lt_add_left (Nat.mod_lt n p) _)

theorem exactQuotient {d n : Nat} (p : 0 < d) (h : d ∣ n) : d*(n/d)=n := by
  have t := tight n d p
  obtain ⟨k,e⟩ := h
  have lt : k < n/d+1 := by
    apply Nat.lt_of_not_ge
    intro g
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left d g) (Nat.le_of_eq e.symm)) t.2
  exact Nat.le_antisymm t.1 (Nat.le_trans (Nat.le_of_eq e)
    (Nat.mul_le_mul_left d (Nat.le_of_lt_succ lt)))

theorem shrink {m n g : Nat} (p : 0 < g) (e : g=m.gcd n) :
    (m/g).Coprime (n/g) := by
  let h := Nat.gcd (m/g) (n/g)
  have gh (x : Nat) (a : g ∣ x) (b : h ∣ x/g) : g*h ∣ x := by
    have z := exactQuotient p a
    obtain ⟨u,w⟩ := b
    rw [w] at z
    refine ⟨u,z.symm.trans ?_⟩
    clear w z
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ h,Nat.mul_add,ih,Nat.mul_succ]
  have q := euclidDvd m n
  rw [← e] at q
  have u := euclidDvd (m/g) (n/g)
  have v := greatest (gh m q.1 u.1) (gh n q.2 u.2)
  rw [← e] at v
  have small := dvdBound p v
  have k : h ≤ 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans small (Nat.le_of_eq (Nat.mul_one _).symm)) p
  have nz : h ≠ 0 := by
    intro z
    obtain ⟨a,w⟩ := v
    rw [z,Nat.mul_zero,Nat.zero_mul] at w
    exact Nat.ne_of_gt p w
  exact Nat.le_antisymm k (Nat.pos_of_ne_zero nz)

theorem reduced : oldType% Rat.normalize.reduced := by
  intro num den g dn e
  have q := euclidDvd num.natAbs den
  rw [← e] at q
  have p : 0 < g := by
    obtain ⟨u,w⟩ := q.2
    cases g with
    | zero => rw [Nat.zero_mul] at w; exact False.elim (dn w)
    | succ _ => exact Nat.succ_pos _
  have eq : (num / (g : Int)).natAbs = num.natAbs/g := by
    cases num with
    | ofNat n => rfl
    | negSucc n =>
      have t := tight n g p
      have w : g*((n+1)/g) = n+1 := exactQuotient p q.1
      have x : (n+1)/g ≤ n/g+1 := Nat.le_of_mul_le_mul_left
        (Nat.le_trans (Nat.le_of_eq w) t.2) p
      have y : n/g < (n+1)/g := by
        apply Nat.lt_of_not_ge
        intro k
        exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left g k) t.1)
          (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) w.symm)
      cases g with
      | zero => exact False.elim (Nat.lt_irrefl 0 p)
      | succ g => exact Nat.le_antisymm y x
  rw [eq]
  exact shrink p e

end Concise.Front
