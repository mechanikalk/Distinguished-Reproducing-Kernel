import NativeGenerationFrameAxis

/-! Projection lifts a test on the unit column to every direction.
Passing the zero-column argument through the axis correspondence
handles the first axis without an extra transitivity law for radiality. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Corner Grid)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f i o a b x y z w k : X}

namespace Frame
variable (h : Frame Q e f) (m : Movements Q e)
include h

omit h in
theorem transfer_high (d : Bridge Q Q S) (s : S e f)
    (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
    (g : Grid Q e f a b x) (sv : S b y) : Same Q f x y := by
  obtain ⟨_,_,c,r,bw,xw⟩ := g.2.2.2
  exact link xw (flip (d.same s sv (fix c r) bw))

theorem height (gx : Grid Q e f a b x) (gy : Grid Q e f k b y) : Same Q f x y := by
  obtain ⟨_,d,s,fix⟩ := h.swap
  obtain ⟨_,v⟩ := d.left b
  exact link (transfer_high d s fix gx v) (flip (transfer_high d s fix gy v))

include m

theorem rows (gx : Grid Q e f a b x) (gy : Grid Q e f a b y) : SameRow Q x y :=
  h.rank m (link (flip gx.2.2.1) gy.2.2.1) (h.height gx gy)

theorem strip (ho : Origin Q o) (g : Grid Q e f a o x) : x=a :=
  h.axis g.1 (h.rows m g (h.on_axis ho g.1))

theorem axis_of_low (ho : Origin Q o) (low : Same Q f o x) : Radial Q e x := by
  obtain ⟨_,_,g⟩ := h.cover x
  have eq := h.axis g.1 (h.rank m (flip g.2.2.1) (link (flip low) (h.low ho g.1)))
  exact eq.symm ▸ g.1

theorem pull (d : Bridge Q Q S) (s : S e f)
    (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
    (ho : Origin Q o) (g : Grid Q e f o b x) : S b x := by
  obtain ⟨y,t,_,ry⟩ := d.ray s g.2.1
  have rows := h.rank m (link (flip g.2.2.1) (h.vertical ho ry)) (transfer_high d s fix g t)
  obtain ⟨u,su⟩ := d.right x
  have same : SameRow Q u b := by
    intro z
    obtain ⟨_,sz⟩ := d.left z
    exact (d.edge su sz).trans ((rows _).trans (d.edge t sz).symm)
  exact h.axis g.2.1 same ▸ su

theorem calibration (ho : Origin Q o) (gx : Grid Q e f o a x) (gy : Grid Q e f o b y) :
    Q x y ↔ Q a b := by
  obtain ⟨_,d,s,fix⟩ := h.swap
  exact (d.edge (h.pull m d s fix ho gx) (h.pull m d s fix ho gy)).symm

theorem horizontal (rx : Radial Q e x) (nx : ¬ Origin Q x) (r : Radial Q x y) :
    Radial Q e y := by
  obtain ⟨_,d,s,_⟩ := h.swap
  obtain ⟨o,ho⟩ := h.origin
  obtain ⟨_,so⟩ := d.left o
  have hu := (d.origin so).mp ho
  obtain ⟨_,sx⟩ := d.right x
  obtain ⟨_,sy,_,ry⟩ := d.flip.ray sx r
  have low := d.flip.same s so sx (h.low hu rx)
  have along := h.along ho (fun hz => nx ((d.origin sx).mp hz)) low ry
  exact h.axis_of_low m hu (d.same s so sy along)

theorem split (r : Radial Q e a) : Origin Q a ∨ ¬ Origin Q a := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,t⟩ := m.shifts
  obtain ⟨y,u⟩ := t.total e a
  have low := t.compatible h.upright ident (h.low ho r) (t.zero ho e).2 u
  rcases h.axis_of_low m ho (link (h.low ho (.inl rfl)) low) with eq|apart
  · left
    rw [← eq] at u
    have zero := t.back h.unit (t.zero ho e).2 u ident
    exact fun z hit => ho _ ((h.rank m zero (h.low ho r) z).mpr hit)
  · right
    intro ha
    have same := t.compatible h.unit ident ident (t.zero ha e).2 u
    have eq := h.axis (.inl rfl) (h.rank m (flip same) (flip low))
    exact h.unit fun z hit => apart ⟨z,hit,eq.symm ▸ hit⟩

theorem column (s : Same Q e e x) : ¬ Origin Q x := by
  intro hx
  have eq := h.axis (.inl rfl) (h.rank m (flip s) (h.low hx (.inl rfl)))
  exact h.unit (eq ▸ hx)

theorem transitive (sw : Sweep Q e) : Direction.Transitive Q e := by
  intro x
  obtain ⟨a,_,g⟩ := h.cover x
  rcases h.split m g.1 with ho|ne
  · obtain ⟨_,d,s,fix⟩ := h.swap
    have v := h.pull m d s fix ho g
    exact ⟨_,_,d.flip,v,g.2.1⟩
  · obtain ⟨y,_,gy,r,_⟩ := h.projection _ _ _ _ g (fun h => ne h.1) (.inl rfl)
    obtain ⟨_,_,d,sy,ry⟩ := sw y gy.2.2.1
    obtain ⟨_,sx,_,rx⟩ := d.ray sy r
    exact ⟨_,_,d,sx,h.horizontal m ry (fun hz => h.column m gy.2.2.1 ((d.origin sy).mpr hz)) rx⟩

theorem symmetric (sw : Sweep Q e) (x y : X) (q : Q x y) : Q y x := by
  obtain ⟨_,_,d,sx,r⟩ := h.transitive m sw x
  obtain ⟨_,sy⟩ := d.left y
  exact (d.edge sy sx).mpr (h.reverse r ((d.edge sx sy).mp q))

theorem incidence (sw : Sweep Q e) : Seed.Incidence Q e f := by
  have sym := h.symmetric m sw
  refine ⟨h.origin,h.unit,h.normal,h.projection,h.cover,fun _ _ _ => h.strip m,?_,
    fun _ _ _ => ⟨sym _ _,sym _ _⟩,fun ho => h.calibration m ho,?_⟩
  · intro a b x y gx gy
    have rows := h.rows m gx gy
    exact ⟨rows,fun t => ⟨fun v => sym _ _ ((rows t).mp (sym _ _ v)),
      fun v => sym _ _ ((rows t).mpr (sym _ _ v))⟩⟩
  · intro x y z xy xz ray
    exact ray.resolve_right (fun no => no ⟨x,sym _ _ xy,sym _ _ xz⟩)

end Frame
#print axioms Frame.rows
#print axioms Frame.strip
#print axioms Frame.calibration
#print axioms Frame.split
#print axioms Frame.transitive
#print axioms Frame.symmetric
#print axioms Frame.incidence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
