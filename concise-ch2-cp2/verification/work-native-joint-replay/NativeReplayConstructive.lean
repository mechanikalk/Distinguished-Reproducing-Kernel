import NativeReplayConstructiveShift

/-! A constructive reading of all integer terms. Only the local point
steps, literal uniqueness and the signed inductions are used to compare
the codes. The chart is not needed. -/
set_option genInjectivity false
set_option maxHeartbeats 1700000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Numeral Origin Plus Opposite Times)
open SignedInduction (walk shift_add shift_mul cancel remove commute gap_iff nat_gap)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

namespace IntegerSteps
variable {a b : Int} {x y z : X} (h : IntegerSteps Q e f)
include h

private theorem pair_induction (g : Int → Int) (P : X → X → Prop)
    (start : ∀ y z, IntegerReading Q e f 0 y → IntegerReading Q e f (g 0) z → P y z)
    (move : ∀ k y z u v, IntegerReading Q e f k y → IntegerReading Q e f (g k) z →
      IntegerReading Q e f (nextLiteral k) u → IntegerReading Q e f (g (nextLiteral k)) v →
      (P y z ↔ P u v)) (b : Int) :
    ∀ y z, IntegerReading Q e f b y → IntegerReading Q e f (g b) z → P y z := by
  refine walk (fun j => ∀ y z, IntegerReading Q e f j y →
    IntegerReading Q e f (g j) z → P y z) start (fun k => ?_) b
  obtain ⟨y,hy⟩ := h.draw k
  obtain ⟨z,hz⟩ := h.draw (g k)
  obtain ⟨u,hu⟩ := h.draw (nextLiteral k)
  obtain ⟨v,hv⟩ := h.draw (g (nextLiteral k))
  exact ⟨fun ih _ _ hp hq => (move _ _ _ _ _ hy hz hp hq).mp (ih y z hy hz),
    fun ih _ _ hp hq => (move _ _ _ _ _ hp hq hu hv).mpr (ih u v hu hv)⟩

theorem step_sum (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b y)
    (hz : IntegerReading Q e f (a+b) z) : StepSum Q e f x y z := by
  refine h.pair_induction (fun k => a+k) (StepSum Q e f x) ?_ ?_ b y z hy hz
  · intro r s hr hs
    have hs' : IntegerReading Q e f a s := (Int.add_zero a) ▸ hs
    exact (h.unique hx hs') ▸ h.plus_zero x r ⟨a,hx⟩ hr
  · intro k r s t v hr hs ht hv
    have hw : IntegerReading Q e f (nextLiteral (a+k)) v := (shift_add a k) ▸ hv
    exact h.plus_step _ _ _ _ _ ⟨a,hx⟩ ⟨k,hr,ht⟩ ⟨a+k,hs,hw⟩

theorem step_product (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b y)
    (hz : IntegerReading Q e f (a*b) z) : StepProduct Q e f x y z := by
  refine h.pair_induction (fun k => a*k) (StepProduct Q e f x) ?_ ?_ b y z hy hz
  · intro r s hr hs
    have hs' : IntegerReading Q e f 0 s := (Int.mul_zero a) ▸ hs
    exact (h.unique hr hs') ▸ h.times_zero x r ⟨a,hx⟩ hr
  · intro k r s t v hr hs ht hv
    have hw : IntegerReading Q e f (a+a*k) v := (shift_mul a k) ▸ hv
    exact h.times_step _ _ _ _ _ ⟨a,hx⟩ ⟨k,hr,ht⟩ ⟨a*k,hs⟩
      (((h.step_sum hx hs hw).1 v).mpr rfl)

private theorem noncycle (hx : IntegerReading Q e f a x)
    (hy : IntegerReading Q e f b x) (n : Nat) (gap : a+(n.succ : Int)=b) : False := by
  obtain ⟨u,hu⟩ := h.draw (n.succ : Int)
  obtain ⟨o,ho⟩ := h.draw 0
  have h0 := ((h.plus_zero x o ⟨a,hx⟩ ho).1 _).mpr rfl
  have he := ((h.step_sum hx hu (gap.symm ▸ hy)).2 _).mp h0
  exact h.apart n u hu (he ▸ ho)

theorem distinct (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b x) :
    a=b := by
  have he := remove a b
  cases gap : b-a with
  | ofNat n =>
    rw [gap] at he
    cases n with
    | zero => exact (Int.add_zero _).symm.trans he
    | succ n => exact False.elim (h.noncycle hx hy n he)
  | negSucc n =>
    rw [gap] at he
    have ht : (n.succ : Int)+b=a :=
      (congrArg (fun t => (n.succ : Int)+t) he.symm).trans (remove _ _)
    exact False.elim (h.noncycle hy hx n ((commute _ _).trans ht))

private theorem mark : IntegerReading Q e f 1 e := by
  obtain ⟨x,hx⟩ := h.draw 1
  have hn : Numeral Q e f 1 x := hx
  obtain ⟨o,ho,hp⟩ := hn
  have h0 : IntegerReading Q e f 0 o := ho
  have he := ((h.step_sum h0 hx hx).2 _).mp hp
  exact he.symm ▸ hx

private theorem opposite_graph (hx : IntegerReading Q e f a x)
    (hz : IntegerReading Q e f (-a) z) (t : X) : Opposite Q e f x t ↔ t=z := by
  have solve (o : X) (ho : Origin Q o) : Plus Q e f x t o ↔ t=z :=
    (h.step_sum hx hz ((cancel a).symm ▸ (show IntegerReading Q e f 0 o from ho))).2 _
  obtain ⟨o,ho⟩ := h.draw 0
  exact ⟨fun ⟨r,hr,hp⟩ => (solve r hr).mp hp,fun he => ⟨o,ho,(solve o ho).mpr he⟩⟩

omit h in
private theorem substitute {A : X → Prop} (x : X) (hx : ∀ t, A t ↔ t=x) (P : X → Prop) :
    (∃ t, A t ∧ P t) ↔ P x :=
  ⟨fun ⟨t,ht,hp⟩ => (hx t).mp ht ▸ hp,fun hp => ⟨x,(hx x).mpr rfl,hp⟩⟩

theorem evaluate (t : IntegerTerm) :
    ∃ x, IntegerReading Q e f t.value x ∧ ∀ y, IntegerTerm.Draw Q e f t y ↔ y=x := by
  have lit (a : Int) : ∃ x, IntegerReading Q e f a x ∧ ∀ y, IntegerReading Q e f a y ↔ y=x := by
    obtain ⟨r,hr⟩ := h.draw a
    exact ⟨r,hr,fun _ => ⟨fun hp => h.unique hp hr,fun he => he.symm ▸ hr⟩⟩
  induction t with
  | lit a => exact lit a
  | nat m => exact lit (.ofNat m)
  | one => exact ⟨e,h.mark,fun _ => Iff.rfl⟩
  | neg a ih =>
    obtain ⟨r,hr,gr⟩ := ih
    obtain ⟨s,hs⟩ := h.draw (-a.value)
    exact ⟨s,hs,fun x => (substitute r gr (fun y => Opposite Q e f y x)).trans
      (h.opposite_graph hr hs x)⟩
  | add a b ih jh =>
    obtain ⟨r,hr,gr⟩ := ih
    obtain ⟨s,hs,gs⟩ := jh
    obtain ⟨t,ht⟩ := h.draw (a.value+b.value)
    refine ⟨t,ht,fun x => ?_⟩
    exact (substitute r gr (fun y => ∃ z, IntegerTerm.Draw Q e f b z ∧ Plus Q e f y z x)).trans
      ((substitute s gs (fun z => Plus Q e f r z x)).trans ((h.step_sum hr hs ht).1 x))
  | mul a b ih jh =>
    obtain ⟨r,hr,gr⟩ := ih
    obtain ⟨s,hs,gs⟩ := jh
    obtain ⟨t,ht⟩ := h.draw (a.value*b.value)
    refine ⟨t,ht,fun x => ?_⟩
    exact (substitute r gr (fun y => ∃ z, IntegerTerm.Draw Q e f b z ∧ Times Q e f y z x)).trans
      ((substitute s gs (fun z => Times Q e f r z x)).trans (h.step_product hr hs ht x))
  | sub a b ih jh =>
    obtain ⟨r,hr,gr⟩ := ih
    obtain ⟨s,hs,gs⟩ := jh
    obtain ⟨t,ht⟩ := h.draw (a.value-b.value)
    have hu : IntegerReading Q e f (b.value+(a.value-b.value)) r := (remove _ _).symm ▸ hr
    refine ⟨t,ht,fun x => ?_⟩
    exact (substitute r gr (fun y => ∃ z, IntegerTerm.Draw Q e f b z ∧ Plus Q e f z x y)).trans
      ((substitute s gs (fun z => Plus Q e f z x r)).trans ((h.step_sum hs ht hu).2 x))

theorem term_equal (u v : IntegerTerm) :
    IntegerTerm.Equal Q e f u v ↔ u.value=v.value := by
  obtain ⟨r,hr,gr⟩ := h.evaluate u
  obtain ⟨s,hs,gs⟩ := h.evaluate v
  constructor
  · rintro ⟨x,hx,hy⟩
    have he := ((gr x).mp hx).symm.trans ((gs x).mp hy)
    exact h.distinct hr (he.symm ▸ hs)
  · intro he
    exact ⟨r,(gr r).mpr rfl,(gs r).mpr (h.unique (he ▸ hr) hs)⟩

theorem term_less (u v : IntegerTerm) :
    IntegerTerm.Less Q e f u v ↔ u.value<v.value :=
  (less_gap Q e f u v).trans ((exists_congr (fun n =>
    h.term_equal (.add u (.nat (Nat.succ n))) v)).trans (gap_iff u.value v.value))

theorem index_order (n m : Nat) : PointNatLE Q e f n m ↔ n≤m := by
  have he := (h.term_equal (.nat n) (.nat m)).trans Int.ofNat_inj
  have hl := (h.term_less (.nat n) (.nat m)).trans ((gap_iff n m).symm.trans (nat_gap n m))
  constructor
  · rintro ⟨x,hx,y,hy,ha|hb⟩
    · exact Nat.le_of_eq (he.mp ⟨x,hx,ha.symm ▸ hy⟩)
    · exact Nat.le_of_lt (hl.mp ⟨x,hx,y,hy,hb⟩)
  · intro hle
    cases Nat.eq_or_lt_of_le hle with
    | inl ha =>
      obtain ⟨x,hx,hy⟩ := he.mpr ha
      exact ⟨x,hx,x,hy,.inl rfl⟩
    | inr hb =>
      obtain ⟨x,hx,y,hy,hg⟩ := hl.mpr hb
      exact ⟨x,hx,y,hy,.inr hg⟩

theorem code_arithmetic : CodeAgreement Q e f :=
  compare_codes h.term_equal h.term_less h.index_order

end IntegerSteps

theorem PointGround.code_arithmetic (h : PointGround Q e f i) : CodeAgreement Q e f :=
  h.integers.code_arithmetic

#print axioms IntegerSteps.step_sum
#print axioms IntegerSteps.step_product
#print axioms IntegerSteps.distinct
#print axioms IntegerSteps.evaluate
#print axioms IntegerSteps.term_equal
#print axioms IntegerSteps.term_less
#print axioms IntegerSteps.index_order
#print axioms IntegerSteps.code_arithmetic
#print axioms PointGround.code_arithmetic
end Concise.NativeIncidenceDiagram
