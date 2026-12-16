import NativeAxisLanguage

/-! The difference annihilates the signal. If the difference vanishes,
the second equation sets the signal to the unit. Otherwise projection
gives a reciprocal and cancellation forces the signal to the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Times Bit)
open PencilMoves (zero_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w : X}

section Direct
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p

private theorem right_zero {o d : X} (hd : Radial Q e d) (ho : Origin Q o) :
    Times Q e f d o o :=
  ⟨d,e,p.on_axis hd ho,p.on_axis (.inl rfl) ho,hd⟩

theorem equal_inputs (g : EqualSignal Q e f x y z) : Radial Q e x ∧ Radial Q e y := by
  obtain ⟨_,_,_,_,ho,sum,_⟩ := g
  exact ⟨sum.1,((p.vertical ho).mpr sum).axes.1⟩

include r pr

theorem equal_iff_direct (hx : Radial Q e x) (hy : Radial Q e y) :
    EqualSignal Q e f x y z ↔ (x=y ∧ z=e) ∨ (x≠y ∧ Origin Q z) := by
  constructor
  · rintro ⟨d,t,b,o,ho,delta,ann,mul,total⟩
    rcases p.axis_split r hx hy with eq|ne
    · subst x
      have hd : Origin Q d := p.cancel ho (p.plus_zero hy ho) delta ▸ ho
      have hb : Origin Q b := fun k hk =>
        (p.factors_nonzero r pr mul (fun hz => hz k hk)).1 hd
      exact .inl ⟨rfl,p.cancel ho total (p.commute ho (p.plus_zero (.inl rfl) hb))⟩
    · have nd : ¬ Origin Q d := fun hd => ne (p.single ho delta (p.plus_zero hy hd))
      have rd := ((p.vertical ho).mpr delta).axes.2.1
      exact .inr ⟨ne,cancel_factor (p.full_rays r pr) nd (right_zero p rd ho) ann ▸ ho⟩
  · rintro (⟨rfl,unit⟩|⟨ne,hz⟩)
    · subst z
      obtain ⟨o,ho⟩ := r.origin
      have mul := p.times_one r (zero_axis ho)
      exact ⟨o,e,o,o,ho,p.plus_zero hx ho,mul,mul,p.commute ho (p.plus_zero (.inl rfl) ho)⟩
    · obtain ⟨d,delta⟩ := p.solve hz hy hx
      have nd : ¬ Origin Q d := fun hd => ne (p.single hz delta (p.plus_zero hy hd))
      have rd := ((p.vertical hz).mpr delta).axes.2.1
      obtain ⟨t,_,inv,_⟩ := p.divide pr rd nd (.inl rfl)
      exact ⟨d,t,e,z,hz,delta,right_zero p rd hz,inv,p.plus_zero (.inl rfl) hz⟩

theorem equal_total (hx : Radial Q e x) (hy : Radial Q e y) :
    ∃ z, EqualSignal Q e f x y z ∧ Bit Q e z := by
  rcases p.axis_split r hx hy with eq|ne
  · exact ⟨e,(equal_iff_direct p r pr hx hy).mpr (.inl ⟨eq,rfl⟩),.inr rfl⟩
  · obtain ⟨o,ho⟩ := r.origin
    exact ⟨o,(equal_iff_direct p r pr hx hy).mpr (.inr ⟨ne,ho⟩),.inl ho⟩

theorem equal_unique (hx : Radial Q e x) (hy : Radial Q e y)
    (g : EqualSignal Q e f x y z) (k : EqualSignal Q e f x y w) : z=w := by
  rcases (equal_iff_direct p r pr hx hy).mp g with ⟨eq,hz⟩|⟨ne,hz⟩
  · exact hz.trans (((equal_iff_direct p r pr hx hy).mp k).resolve_right (fun c => c.1 eq)).2.symm
  · exact p.zero_unique hz (((equal_iff_direct p r pr hx hy).mp k).resolve_left (fun c => ne c.1)).2

theorem equal_domain :
    (∃ z, EqualSignal Q e f x y z ∧ ∀ w, EqualSignal Q e f x y w → w=z) ↔
      Radial Q e x ∧ Radial Q e y := by
  refine ⟨fun ⟨_,g,_⟩ => equal_inputs p g,?_⟩
  rintro ⟨hx,hy⟩
  obtain ⟨z,g,_⟩ := equal_total p r pr hx hy
  exact ⟨z,g,fun _ k => equal_unique p r pr hx hy k g⟩

theorem equal_read (hx : Radial Q e x) (hy : Radial Q e y)
    (g : EqualSignal Q e f x y z) : z=e ↔ x=y := by
  rcases (equal_iff_direct p r pr hx hy).mp g with ⟨eq,hz⟩|⟨ne,hz⟩
  · exact ⟨fun _ => eq,fun _ => hz⟩
  · exact ⟨fun t => False.elim (p.unit_from_reflection r (t ▸ hz)),fun t => False.elim (ne t)⟩

theorem equal_high (hx : Radial Q e x) (hy : Radial Q e y) :
    EqualSignal Q e f x y e ↔ x=y :=
  ⟨fun g => (equal_read p r pr hx hy g).mp rfl,
    fun eq => (equal_iff_direct p r pr hx hy).mpr (.inl ⟨eq,rfl⟩)⟩

theorem equal_row_iff (hx : Radial Q e x) (hy : Radial Q e y) :
    EqualSignal Q e f x y e ↔ SameRow Q x y := by
  apply (equal_high p r pr hx hy).trans
  exact ⟨fun eq _ => eq ▸ Iff.rfl,fun h => (p.radial_extensionality r x y hx hy h).1⟩

end Direct

theorem equal_iff (h : Three Q e f i) (hx : Radial Q e x) (hy : Radial Q e y) :
    EqualSignal Q e f x y z ↔ PointCheck.Same Q e x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact equal_iff_direct p r pr hx hy

#print axioms right_zero
#print axioms equal_inputs
#print axioms equal_iff_direct
#print axioms equal_total
#print axioms equal_unique
#print axioms equal_domain
#print axioms equal_read
#print axioms equal_high
#print axioms equal_row_iff
#print axioms equal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Axis
