import NativeDirectionDual

/-! The axes detect just the origin. Reversible shifts turn this local
test into separation of arbitrary rows. A single incidence correspondence
sends the unit to the other mark and fixes points on the diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Corner Grid)
open PencilMoves (zero_axis)
variable {X : Type} {Q S : X → X → Prop} {e f i o a b x y z w k : X}

def FlipAxes (Q : X → X → Prop) (e f : X) :=
  ∃ S, Bridge Q Q S ∧ S e f ∧
    ∀ {k x}, Corner Q e f k → Radial Q k x → S x x

structure Frame (Q : X → X → Prop) (e f : X) : Prop where
  origin : ∃ o, Origin Q o
  perpendicular : ∃ x, ¬ Origin Q x ∧ ∀ t, Radial Q e t → ¬ Q x t
  projection : Projection Q e f
  cover : ∀ x, ∃ a b, Grid Q e f a b x
  detect : ∀ {x}, (∀ t, Radial Q e t ∨ Radial Q f t → ¬ Q x t) → Origin Q x
  axis : ∀ {a x}, Radial Q e a → SameRow Q x a → x=a
  reverse : ∀ {a x}, Radial Q e a → Q a x → Q x a
  swap : FlipAxes Q e f

namespace Frame
variable (h : Frame Q e f)
include h

theorem unit : ¬ Origin Q e := by
  obtain ⟨_,n,g⟩ := h.perpendicular
  exact fun ho => n (fun t => g t (.inr fun ⟨_,l,_⟩ => ho _ l))

theorem upright : ¬ Origin Q f := by
  obtain ⟨_,d,s,_⟩ := h.swap
  exact fun u => h.unit ((d.origin s).mpr u)

theorem corner : ∃ k, Corner Q e f k := by
  obtain ⟨_,_,_,_,_,k,_,c,_⟩ := h.cover e
  exact ⟨k,c⟩

theorem right_zero (ho : Origin Q o) (x : X) : ¬ Q x o := by
  obtain ⟨_,_,g⟩ := h.cover x
  exact fun u => ho _ (h.reverse g.1 ((g.2.2.1 _ (zero_axis ho)).mpr u))

theorem rank (m : Movements Q e) (hx : Same Q e x y) (hy : Same Q f x y) :
    SameRow Q x y := by
  obtain ⟨_,ho⟩ := h.origin
  obtain ⟨_,s⟩ := m.shifts
  obtain ⟨d,u⟩ := s.onto x y
  have hd : Origin Q d := by
    apply h.detect
    intro t ht g
    rcases ht with r|r
    · exact ho _ ((s.back h.unit (s.zero ho x).2 u hx t r).mpr g)
    · exact ho _ ((s.back h.upright (s.zero ho x).2 u hy t r).mpr g)
  intro k
  have step (n : ¬ Origin Q k) : Q x k ↔ Q y k :=
    s.compatible n ident (fun t _ => ⟨fun g => (ho t g).elim,fun g => (hd t g).elim⟩)
      (s.zero ho x).2 u k (.inl rfl)
  exact ⟨fun g => (step fun a => h.right_zero a _ g).mp g,
    fun g => (step fun a => h.right_zero a _ g).mpr g⟩

theorem bottom (ho : Origin Q o) : Grid Q e f o o o := by
  obtain ⟨_,c⟩ := h.corner
  exact ⟨zero_axis ho,zero_axis ho,ident,_,_,c,zero_axis ho,ident,ident⟩

theorem vanish (ho : Origin Q o) (g : Grid Q e f o o x) : Origin Q x := by
  obtain ⟨_,d,s,fix⟩ := h.swap
  obtain ⟨_,u⟩ := d.left o
  have hu := (d.origin u).mp ho
  obtain ⟨_,_,c,r,a,b⟩ := g.2.2.2
  have high := link (d.same s u (fix c r) a) (flip b)
  apply h.detect
  intro t ht j
  exact ht.elim (fun v => ho _ ((g.2.2.1 t v).mpr j)) (fun v => hu _ ((high t v).mpr j))

theorem first_zero (ho : Origin Q o) (sx : Same Q e o x) : ∃ b, Grid Q e f o b x := by
  obtain ⟨_,_,g⟩ := h.cover x
  exact ⟨_,zero_axis ho,g.2.1,sx,g.2.2.2⟩

theorem cross (ho : Origin Q o) (g : Grid Q e f o b x) (ny : ¬ Origin Q x)
    (a0 : Grid Q e f a k y) (r : Radial Q x y) : Origin Q a := by
  intro t hit
  obtain ⟨_,_,_,_,unique⟩ := h.projection _ _ _ _ a0 (fun h => h.1 _ hit) (zero_axis ho)
  have eq := (unique _ _ _ a0 g r).trans
    (unique _ _ _ a0 (h.bottom ho) (swap_radial (zero_axis ho))).symm
  exact ny (h.vanish ho (eq ▸ g))

theorem along (ho : Origin Q o) (nx : ¬ Origin Q x) (s : Same Q e o x)
    (r : Radial Q x y) : Same Q e o y := by
  obtain ⟨_,gx⟩ := h.first_zero ho s
  obtain ⟨_,_,gy⟩ := h.cover y
  have zero := h.cross ho gx nx gy r
  exact fun t rt => ⟨fun j => (ho _ j).elim,
    fun j => (zero _ ((gy.2.2.1 t rt).mpr j)).elim⟩

theorem at_second (ho : Origin Q o) : Same Q e o f := by
  obtain ⟨x,n,k⟩ := h.perpendicular
  have s : Same Q e o x := fun t r => ⟨fun j => (ho _ j).elim,fun j => (k t r j).elim⟩
  obtain ⟨_,g⟩ := h.first_zero ho s
  intro t r
  refine ⟨fun j => (ho _ j).elim,?_⟩
  intro j
  have away : ¬ Radial Q f x :=
    fun u => ho _ ((h.along ho n s (swap_radial u) t r).mpr j)
  obtain ⟨_,_,_,_,unique⟩ := h.projection _ _ _ _ g (fun h => away h.2) (zero_axis ho)
  have eq := (unique _ _ _ g g (.inl rfl)).trans
    (unique _ _ _ g (h.bottom ho) (swap_radial (zero_axis ho))).symm
  exact (n (h.vanish ho (eq ▸ g))).elim

theorem normal : Normal Q e f := by
  obtain ⟨_,ho⟩ := h.origin
  exact fun _ r u => ho _ ((h.at_second ho _ r).mpr (h.reverse r u))

theorem vertical (ho : Origin Q o) (r : Radial Q f x) : Same Q e o x :=
  h.along ho h.upright (h.at_second ho) r

theorem low (ho : Origin Q o) (r : Radial Q e x) : Same Q f o x :=
  fun _ v => ⟨fun j => (ho _ j).elim,
    fun j => (ho _ ((h.vertical ho v _ r).mpr (h.reverse r j))).elim⟩

theorem on_axis (ho : Origin Q o) (r : Radial Q e x) : Grid Q e f x o x := by
  obtain ⟨_,c⟩ := h.corner
  exact ⟨r,zero_axis ho,ident,_,_,c,zero_axis ho,ident,flip (h.low ho r)⟩

end Frame
#print axioms Frame.unit
#print axioms Frame.rank
#print axioms Frame.vanish
#print axioms Frame.normal
#print axioms Frame.on_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
