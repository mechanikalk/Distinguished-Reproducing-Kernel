import NativeStepTransfer
import NativeStepRay

/-! Derive the signed reading rules. Reflection gives an origin and
rules out a zero unit. The forward motions suffice for the backwards
steps because the two pencil projections separate heights. -/
set_option genInjectivity false
set_option maxHeartbeats 1900000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Numeral ChartMap)
variable {X : Type} {Q : X → X → Prop} {e f i a b c o x y z u v : X}

theorem Reflection.origin (r : Reflection Q e f i) : ∃ o, Origin Q o := by
  obtain ⟨_,_,_,o,ho,_⟩ := r -- unpack the opposite in the next step
  exact ⟨_,o.2.1⟩

/-- The section test leaves the distinction between unit and origin open. -/
structure Sections (Q : X → X → Prop) (e f : X) : Prop where
  mark : ∀ o, Origin Q o → Grid Q e f o e f
  sectionAt : ∀ a b z t, Grid Q e f a b z → ¬ (Origin Q a ∧ Radial Q f z) →
    Radial Q e t → ∃ u y, Grid Q e f t y u ∧ Radial Q u z ∧
      ∀ z' v w, Grid Q e f a b z' → Grid Q e f t v w → Radial Q w z' → v=y

theorem Rays.sections (r : Rays Q e f) : Sections Q e f := ⟨r.mark,r.sectionAt⟩

namespace PencilMoves
variable (p : PencilMoves Q e f)
include p

theorem rays (r : Reflection Q e f i) (s : Sections Q e f) : Rays Q e f := by
  refine ⟨?_,s.mark,s.sectionAt⟩
  intro he
  obtain ⟨g,ge,_,_,test⟩ := r
  have axis : Radial Q e e := .inl rfl
  have h := p.on_axis axis he
  apply he e
  apply (test e e axis axis).mpr
  rw [ge]
  exact ⟨e,⟨e,e,h,h,axis⟩,e,he,p.plus_zero axis he⟩

omit p in
theorem drawn_axis (r : Reflection Q e f i) (h : Drawn Q e f i x) : Radial Q e x := by
  obtain ⟨t,ht⟩ := h
  cases t with
  | zero => exact zero_axis ht
  | one => exact .inl (Eq.symm ht)
  | imag =>
    change x=i at ht
    obtain ⟨_,_,_,⟨_,_,_,_,_,g,_⟩,_⟩ := r
    exact ht.symm ▸ g.1
  | neg =>
    obtain ⟨_,_,_,_,_,_,_,g,_⟩ := ht
    exact g.2.1
  | add =>
    obtain ⟨_,_,_,_,g⟩ := ht
    exact g.1
  | mul =>
    obtain ⟨_,_,_,_,_,_,g,_⟩ := ht
    exact g.2.1
  | inv =>
    obtain ⟨_,_,_,_,_,g,_⟩ := ht
    exact g.2.1

theorem drawings (r : Reflection Q e f i) (s : Rays Q e f) : LeanDrawings Q e f i := by
  obtain ⟨o,ho⟩ := r.origin
  exact s.drawings r p.grid ⟨o,ho⟩ p.make
    (fun _ _ hx hy => p.sum_exists ho (drawn_axis r hx) (drawn_axis r hy))

omit p in
theorem numeral_axis {n : Nat} (h : Numeral Q e f n a) : Radial Q e a := by
  cases n with
  | zero => exact zero_axis h
  | succ _ => obtain ⟨_,_,h⟩ := h; exact h.1

omit p in
theorem literal_axis (h : LiteralPoint Q e f a) : Radial Q e a := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | ofNat n => exact numeral_axis (n:=n) hk
  | negSucc _ =>
    obtain ⟨_,_,_,_,_,_,_,g,_⟩ := hk
    exact g.2.1

theorem numeral (ho : Origin Q o) (n : Nat) : ∃ a, Numeral Q e f n a := by
  induction n with
  | zero => exact ⟨o,ho⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := p.sum_exists ho (numeral_axis ha) (.inl rfl)
    exact ⟨b,a,ha,hb⟩

theorem numeral_single {n : Nat} (ho : Origin Q o)
    (ha : Numeral Q e f n a) (hb : Numeral Q e f n b) : a=b := by
  induction n generalizing a b with
  | zero => exact p.zero_unique ha hb
  | succ n ih =>
    obtain ⟨x,hx,h⟩ := ha
    obtain ⟨y,hy,g⟩ := hb
    exact p.single ho h ((ih hx hy).symm ▸ g)

theorem draw (ho : Origin Q o) (k : Int) : ∃ a, IntegerReading Q e f k a := by
  cases k with
  | ofNat n => exact p.numeral ho n
  | negSucc n =>
    obtain ⟨a,ha⟩ := p.numeral ho n.succ
    obtain ⟨b,hb⟩ := p.solve ho (numeral_axis ha) (zero_axis ho)
    exact ⟨b,a,ha,o,ho,hb⟩

/-- Transfer the unit from one summand to the other. -/
theorem exchange (ho : Origin Q o) (ha : Plus Q e f a e u)
    (hb : Plus Q e f b e v) (h : Plus Q e f u b c) : Plus Q e f a v c := by
  obtain ⟨t,ht⟩ := p.sum_exists ho ((p.vertical ho).mpr ha).axes.1 ((p.vertical ho).mpr hb).axes.1
  obtain ⟨z,hz⟩ := p.sum_exists ho ht.1 (.inl rfl)
  have hu := p.commute ho (p.transport ho (p.commute ho ht) ha hz)
  exact p.single ho hu h ▸ p.transport ho ht hb hz

theorem advance (ho : Origin Q o) (h : LiteralStep Q e f x y) : Plus Q e f x e y := by
  obtain ⟨k,hx,hy⟩ := h
  cases k with
  | ofNat n =>
    change Numeral Q e f n.succ y at hy
    obtain ⟨t,ht,hp⟩ := hy
    exact p.numeral_single ho ht hx ▸ hp
  | negSucc n =>
    change ∃ t, Numeral Q e f n.succ t ∧ Opposite Q e f t x at hx
    obtain ⟨t,⟨a,ha,ht⟩,b,hb,hx⟩ := hx
    obtain ⟨v,hv⟩ := p.sum_exists ho ((p.vertical ho).mpr hx).axes.2.1 (.inl rfl)
    have ha' : Plus Q e f a v o := p.zero_unique hb ho ▸ p.exchange ho ht hv hx
    suffices h : Plus Q e f a y o from p.cancel ho ha' h ▸ hv
    cases n with
    | zero =>
      change Origin Q y at hy
      rw [p.zero_unique ha ho,p.zero_unique hy ho]
      exact p.plus_zero (zero_axis ho) ho
    | succ m =>
      change ∃ t, Numeral Q e f m.succ t ∧ Opposite Q e f t y at hy
      obtain ⟨w,hw,z,hz,hh⟩ := hy
      rw [p.numeral_single ho ha hw,← p.zero_unique hz ho]
      exact hh

theorem shift_sum (ho : Origin Q o) (ha : Radial Q e a) (hb : Plus Q e f b e u)
    (hc : Plus Q e f c e v) : StepSum Q e f a b c ↔ StepSum Q e f a u v := by
  constructor
  · intro h
    exact p.exact_sum ho (p.transport ho ((h.1 _).mpr rfl) hb hc)
  · intro h
    obtain ⟨t,ht⟩ := p.sum_exists ho ha ((p.vertical ho).mpr hb).axes.1
    obtain ⟨w,hw⟩ := p.sum_exists ho ht.1 (.inl rfl)
    have eq := (h.1 _).mp (p.transport ho ht hb hw)
    have he := p.cancel ho (p.commute ho (eq ▸ hw)) (p.commute ho hc)
    exact p.exact_sum ho (he ▸ ht)

omit p in
private theorem beam : Times Q e f a b c ↔ RayPair Q e f e b a c :=
  ⟨fun ⟨x,y,hx,hy,hr⟩ => ⟨y,x,hy,hx,hr⟩, fun ⟨x,y,hx,hy,hr⟩ => ⟨y,x,hy,hx,hr⟩⟩

theorem transport_ray (ho : Origin Q o) (hb : Plus Q e f b e u)
    (hc : Plus Q e f a c v) (h : Times Q e f a b c) : Times Q e f a u v :=
  beam.mpr (p.shear _ _ _ _ _ _ ho ((p.vertical ho).mpr (p.commute ho hb))
    ((p.vertical ho).mpr hc) (beam.mp h))

omit p in
private theorem exact_product (s : Rays Q e f) (h : Times Q e f a b c) :
    StepProduct Q e f a b c :=
  fun _ => ⟨fun g => s.single g h,fun he => he.symm ▸ h⟩

theorem units (r : Reflection Q e f i) (s : Rays Q e f) : UnitSteps Q e f := by
  obtain ⟨o,ho⟩ := r.origin
  refine ⟨p.draw ho,fun _ _ h g => p.exact_sum g (p.plus_zero (literal_axis h) g),
    fun _ _ _ _ _ h k l => p.shift_sum ho (literal_axis h) (p.advance ho k) (p.advance ho l),
    ?_,?_⟩
  · intro x z hx hz
    exact exact_product s ⟨x,e,p.on_axis (literal_axis hx) hz,p.on_axis (.inl rfl) hz,literal_axis hx⟩
  · intro x y a z b hx hy _ hz
    have h := p.advance ho hy
    constructor
    · intro g
      exact exact_product s (p.transport_ray ho h hz ((g _).mpr rfl))
    · intro g
      obtain ⟨k,hk⟩ := p.make e y (.inl rfl) ((p.vertical ho).mpr h).axes.1
      obtain ⟨w,t,hw,hr,_⟩ := s.sectionAt _ _ _ _ hk (fun hc => s.unit hc.1) (literal_axis hx)
      have ht : Times Q e f x y t := ⟨w,k,hw,hk,hr.elim (fun h => .inl h.symm)
        (fun h => .inr (fun ⟨q,hq,hq'⟩ => h ⟨q,hq',hq⟩))⟩
      obtain ⟨v,hv⟩ := p.sum_exists ho (literal_axis hx) hw.2.1
      have he := (g v).mp (p.transport_ray ho h hv ht)
      exact exact_product s (p.cancel ho (he ▸ hv) hz ▸ ht)

end PencilMoves
#print axioms Reflection.origin
#print axioms PencilMoves.rays
#print axioms PencilMoves.drawings
#print axioms PencilMoves.advance
#print axioms PencilMoves.units
end Concise.NativeIncidenceDiagram
