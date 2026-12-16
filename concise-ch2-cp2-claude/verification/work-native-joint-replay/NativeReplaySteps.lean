import NativeReplayIntegerTerms

/-! A signed literal line and two unit-step equations. Both directions
of the sum diagram are tested, so a difference can be read by solving
for the second input. The successor acts on the signed syntax alone. -/
set_option genInjectivity false
set_option maxHeartbeats 1600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Numeral Plus Difference Times ChartMap)
variable {X : Type} {Q : X → X → Prop} {e f : X}

def nextLiteral : Int → Int
  | .ofNat n => .ofNat (.succ n)
  | .negSucc .zero => .ofNat .zero
  | .negSucc (.succ n) => .negSucc n

def LiteralPoint (Q : X → X → Prop) (e f x : X) :=
  ∃ a, IntegerReading Q e f a x

def LiteralStep (Q : X → X → Prop) (e f x y : X) :=
  ∃ a, IntegerReading Q e f a x ∧ IntegerReading Q e f (nextLiteral a) y

def StepSum (Q : X → X → Prop) (e f x y z : X) :=
  (∀ t, Plus Q e f x y t ↔ t=z) ∧ (∀ t, Plus Q e f x t z ↔ t=y)

def StepProduct (Q : X → X → Prop) (e f x y z : X) :=
  ∀ t, Times Q e f x y t ↔ t=z

structure IntegerSteps (Q : X → X → Prop) (e f : X) : Prop where
  draw : ∀ a, ∃ x, IntegerReading Q e f a x
  apart : ∀ n x, Numeral Q e f (Nat.succ n) x → ¬ Origin Q x
  plus_zero : ∀ x o, LiteralPoint Q e f x → Origin Q o → StepSum Q e f x o x
  plus_step : ∀ x y u z v, LiteralPoint Q e f x → LiteralStep Q e f y u →
    LiteralStep Q e f z v → (StepSum Q e f x y z ↔ StepSum Q e f x u v)
  times_zero : ∀ x o, LiteralPoint Q e f x → Origin Q o → StepProduct Q e f x o o
  times_step : ∀ x y u z v, LiteralPoint Q e f x → LiteralStep Q e f y u →
    LiteralPoint Q e f z → Plus Q e f x z v →
    (StepProduct Q e f x y z ↔ StepProduct Q e f x u v)

theorem nextLiteral_eq (a : Int) : nextLiteral a=a+1 := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      rfl

private theorem sum_chart (C : ChartMap Q) (a b c : Int) :
    StepSum Q C.E C.F (intPoint C a) (intPoint C b) (intPoint C c) ↔ c=a+b := by
  constructor
  · intro h
    exact (intPoint_eq C _ _).mp ((int_plus C _ _ _).mp ((h.1 _).mpr rfl))
  · rintro rfl
    refine ⟨int_plus C _ _,fun t => ?_⟩
    change Difference Q C.E C.F (intPoint C (a+b)) (intPoint C a) t ↔ _
    rw [int_difference,show a+b-a=b by omega]

private theorem product_chart (C : ChartMap Q) (a b c : Int) :
    StepProduct Q C.E C.F (intPoint C a) (intPoint C b) (intPoint C c) ↔ c=a*b := by
  constructor
  · intro h
    exact (intPoint_eq C _ _).mp ((int_times C _ _ _).mp ((h _).mpr rfl))
  · rintro rfl
    exact int_times C _ _

theorem chart_steps (C : ChartMap Q) : IntegerSteps Q C.E C.F := by
  constructor
  · intro a
    exact ⟨_,(integer_iff C a _).mpr rfl⟩
  · intro n x hx ho
    have h0 : IntegerReading Q C.E C.F 0 x := ho
    have hn : IntegerReading Q C.E C.F ((n.succ : Nat) : Int) x := hx
    have hh := integer_injective C h0 hn
    omega
  · rintro x o ⟨a,ha⟩ ho
    rw [(integer_iff C a _).mp ha,(integer_iff C 0 _).mp ho,sum_chart]
    omega
  · rintro x y u z v ⟨a,ha⟩ ⟨b,hb,hu⟩ ⟨c,hc,hv⟩
    rw [(integer_iff C a _).mp ha,(integer_iff C b _).mp hb,(integer_iff C _ _).mp hu,
      (integer_iff C c _).mp hc,(integer_iff C _ _).mp hv,sum_chart,sum_chart,
      nextLiteral_eq,nextLiteral_eq]
    omega
  · rintro x o ⟨a,ha⟩ ho
    rw [(integer_iff C a _).mp ha,(integer_iff C 0 _).mp ho,product_chart,Int.mul_zero]
  · rintro x y u z v ⟨a,ha⟩ ⟨b,hb,hu⟩ ⟨c,hc⟩ hp
    obtain rfl := (integer_iff C a x).mp ha
    obtain rfl := (integer_iff C c z).mp hc
    rw [(integer_iff C b _).mp hb,(integer_iff C _ _).mp hu,(int_plus C a c v).mp hp,
      product_chart,product_chart,nextLiteral_eq,Int.mul_add,Int.mul_one]
    omega


namespace IntegerSteps
variable {a b : Int} {x y z : X}

private theorem walk (P : Int → Prop) (base : P 0)
    (step : ∀ a, P a ↔ P (nextLiteral a)) (a : Int) : P a := by
  cases a with
  | ofNat n =>
    induction n with
    | zero => exact base
    | succ n ih => exact (step (.ofNat n)).mp ih
  | negSucc n =>
    induction n with
    | zero => exact (step (.negSucc .zero)).mpr base
    | succ n ih => exact (step (.negSucc (.succ n))).mpr ih

variable (h : IntegerSteps Q e f)
include h

/-- Propagate a relation along two columns of readings. Existence is
enough to pass to adjacent rows, without yet knowing uniqueness. -/
private theorem along (g : Int → Int) (P : X → X → Prop)
    (base : ∀ x y, IntegerReading Q e f 0 x → IntegerReading Q e f (g 0) y → P x y)
    (step : ∀ k x y u v, IntegerReading Q e f k x → IntegerReading Q e f (g k) y →
      IntegerReading Q e f (nextLiteral k) u → IntegerReading Q e f (g (nextLiteral k)) v →
      (P x y ↔ P u v)) (k : Int) :
    ∀ x y, IntegerReading Q e f k x → IntegerReading Q e f (g k) y → P x y := by
  refine walk (fun j => ∀ x y, IntegerReading Q e f j x →
    IntegerReading Q e f (g j) y → P x y) base (fun j => ?_) k
  constructor
  · intro ih u v hu hv
    obtain ⟨x,hx⟩ := h.draw j
    obtain ⟨y,hy⟩ := h.draw (g j)
    exact (step j x y u v hx hy hu hv).mp (ih x y hx hy)
  · intro ih x y hx hy
    obtain ⟨u,hu⟩ := h.draw (nextLiteral j)
    obtain ⟨v,hv⟩ := h.draw (g (nextLiteral j))
    exact (step j x y u v hx hy hu hv).mpr (ih u v hu hv)

theorem origin_unique (hx : Origin Q x) (hy : Origin Q y) : x=y := by
  have h0 : LiteralPoint Q e f x := ⟨0,hx⟩
  exact ((h.plus_zero x y h0 hy).2 x).mp (((h.plus_zero x x h0 hx).1 x).mpr rfl)

theorem unique (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f a y) : x=y := by
  obtain ⟨o,ho⟩ := h.draw 0
  have hl : LiteralPoint Q e f o := ⟨0,ho⟩
  have hs : ∀ x y, IntegerReading Q e f a x → IntegerReading Q e f a y →
      StepSum Q e f o x y := by
    apply h.along id (StepSum Q e f o) _ _ a
    · intro u v hu hv
      rw [h.origin_unique hv ho]
      exact h.plus_zero _ _ hl hu
    · intro k x y u v hx hy hu hv
      exact h.plus_step o x u y v hl ⟨k,hx,hu⟩ ⟨k,hy,hv⟩
  exact ((hs x y hx hy).1 x).mp (((hs x x hx hx).1 x).mpr rfl)

theorem sum (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b y)
    (hz : IntegerReading Q e f (a+b) z) : StepSum Q e f x y z := by
  refine h.along (fun t => a+t) (StepSum Q e f x) ?_ ?_ b y z hy hz
  · intro u v hu hv
    dsimp only at hv
    rw [Int.add_zero] at hv
    rw [h.unique hv hx]
    exact h.plus_zero _ _ ⟨a,hx⟩ hu
  · intro k y z u v hy hz hu hv
    have he : a+nextLiteral k=nextLiteral (a+k) := by
      rw [nextLiteral_eq,nextLiteral_eq,Int.add_assoc]
    dsimp only at hv
    rw [he] at hv
    exact h.plus_step _ _ _ _ _ ⟨a,hx⟩ ⟨k,hy,hu⟩ ⟨a+k,hz,hv⟩

theorem product (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b y)
    (hz : IntegerReading Q e f (a*b) z) : StepProduct Q e f x y z := by
  refine h.along (fun t => a*t) (StepProduct Q e f x) ?_ ?_ b y z hy hz
  · intro u v hu hv
    dsimp only at hv
    rw [Int.mul_zero] at hv
    rw [h.unique hv hu]
    exact h.times_zero _ _ ⟨a,hx⟩ hu
  · intro k y z u v hy hz hu hv
    dsimp only at hv
    rw [nextLiteral_eq,Int.mul_add,Int.mul_one,Int.add_comm] at hv
    exact h.times_step _ _ _ _ _ ⟨a,hx⟩ ⟨k,hy,hu⟩ ⟨_,hz⟩ (((h.sum hx hz hv).1 _).mpr rfl)

theorem one : IntegerReading Q e f 1 e := by
  obtain ⟨o,ho⟩ := h.draw 0
  obtain ⟨x,hx⟩ := h.draw 1
  have hn : Numeral Q e f 1 x := hx
  obtain ⟨w,hw,hp⟩ := hn
  rw [h.origin_unique hw ho] at hp
  have hz : IntegerReading Q e f (0+1) x := hx
  exact (((h.sum ho hx hz).2 _).mp hp).symm ▸ hx

private theorem no_gap (hx : IntegerReading Q e f a x)
    (hy : IntegerReading Q e f b x) (n : Nat) (gap : b-a=(n.succ : Int)) : False := by
  obtain ⟨u,hu⟩ := h.draw (n.succ : Int)
  rw [Int.sub_eq_iff_eq_add'.mp gap] at hy
  obtain ⟨o,ho⟩ := h.draw 0
  have hop : Plus Q e f x o x := ((h.plus_zero x o ⟨a,hx⟩ ho).1 _).mpr rfl
  have eq := ((h.sum hx hu hy).2 _).mp hop
  exact h.apart n u hu (eq ▸ ho)

theorem injective (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b x) :
    a=b := by
  cases gap : a-b with
  | ofNat n =>
    cases n with
    | zero => exact Int.sub_eq_zero.mp gap
    | succ n => exact False.elim (h.no_gap hy hx n gap)
  | negSucc n =>
    apply False.elim
    apply h.no_gap hx hy n
    rw [← Int.neg_sub,gap]
    rfl

theorem opposite (hx : IntegerReading Q e f a x) (hz : IntegerReading Q e f (-a) z) (t : X) :
    NativeIncidencePlane.Opposite Q e f x t ↔ t=z := by
  have he : a+ -a=0 := Int.sub_eq_zero.mpr rfl
  constructor
  · rintro ⟨o,ho,hp⟩
    have hr : IntegerReading Q e f (a+ -a) o := he.symm ▸ (show IntegerReading Q e f 0 o from ho)
    exact ((h.sum hx hz hr).2 _).mp hp
  · rintro rfl
    obtain ⟨o,ho⟩ := h.draw 0
    exact ⟨o,ho,((h.sum hx hz (he.symm ▸ ho)).1 _).mpr rfl⟩

theorem difference (hx : IntegerReading Q e f a x) (hy : IntegerReading Q e f b y)
    (hz : IntegerReading Q e f (a-b) z) (t : X) : Difference Q e f x y t ↔ t=z := by
  have he : b+(a-b)=a := (Int.add_comm _ _).trans (Int.sub_add_cancel a b)
  exact (h.sum hy hz (he.symm ▸ hx)).2 _

private theorem read_as (hx : IntegerReading Q e f a x) (t : X) :
    IntegerReading Q e f a t ↔ t=x :=
  ⟨fun ht => h.unique ht hx,fun he => he.symm ▸ hx⟩

private theorem plug {u : IntegerTerm} {p : X}
    (ih : ∀ t, IntegerTerm.Draw Q e f u t ↔ IntegerReading Q e f u.value t)
    (hp : IntegerReading Q e f u.value p) (P : X → Prop) :
    (∃ t, IntegerTerm.Draw Q e f u t ∧ P t) ↔ P p := by
  constructor
  · rintro ⟨t,ht,pt⟩
    exact h.unique ((ih t).mp ht) hp ▸ pt
  · exact fun pp => ⟨p,(ih p).mpr hp,pp⟩

theorem term (u : IntegerTerm) (x : X) :
    IntegerTerm.Draw Q e f u x ↔ IntegerReading Q e f u.value x := by
  induction u generalizing x with
  | lit a => exact Iff.rfl
  | nat n => exact Iff.rfl
  | one => exact (h.read_as h.one x).symm
  | neg u ih =>
    obtain ⟨p,hp⟩ := h.draw u.value
    obtain ⟨r,hr⟩ := h.draw (-u.value)
    rw [IntegerTerm.Draw,h.plug ih hp,IntegerTerm.value,h.read_as hr]
    exact h.opposite hp hr x
  | add u v ih jh =>
    obtain ⟨p,hp⟩ := h.draw u.value
    obtain ⟨q,hq⟩ := h.draw v.value
    obtain ⟨r,hr⟩ := h.draw (u.value+v.value)
    rw [IntegerTerm.Draw,h.plug ih hp,h.plug jh hq,IntegerTerm.value,h.read_as hr]
    exact (h.sum hp hq hr).1 x
  | mul u v ih jh =>
    obtain ⟨p,hp⟩ := h.draw u.value
    obtain ⟨q,hq⟩ := h.draw v.value
    obtain ⟨r,hr⟩ := h.draw (u.value*v.value)
    rw [IntegerTerm.Draw,h.plug ih hp,h.plug jh hq,IntegerTerm.value,h.read_as hr]
    exact h.product hp hq hr x
  | sub u v ih jh =>
    obtain ⟨p,hp⟩ := h.draw u.value
    obtain ⟨q,hq⟩ := h.draw v.value
    obtain ⟨r,hr⟩ := h.draw (u.value-v.value)
    rw [IntegerTerm.Draw,h.plug ih hp,h.plug jh hq,IntegerTerm.value,h.read_as hr]
    exact h.difference hp hq hr x

theorem equal_iff (u v : IntegerTerm) :
    IntegerTerm.Equal Q e f u v ↔ u.value=v.value := by
  constructor
  · rintro ⟨x,hx,hy⟩
    exact h.injective ((h.term _ _).mp hx) ((h.term _ _).mp hy)
  · intro he
    obtain ⟨x,hx⟩ := h.draw u.value
    exact ⟨x,(h.term _ _).mpr hx,(h.term _ _).mpr (he ▸ hx)⟩

end IntegerSteps
#print axioms nextLiteral
#print axioms IntegerSteps
#print axioms chart_steps
#print axioms IntegerSteps.unique
#print axioms IntegerSteps.sum
#print axioms IntegerSteps.product
#print axioms IntegerSteps.one
#print axioms IntegerSteps.injective
#print axioms IntegerSteps.opposite
#print axioms IntegerSteps.difference
#print axioms IntegerSteps.term
#print axioms IntegerSteps.equal_iff
end Concise.NativeIncidenceDiagram
