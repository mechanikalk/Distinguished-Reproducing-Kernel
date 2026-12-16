import NativeAxisMachine
import NativeAxisEquality
import NativeAxisPair

/-! Invert the point searches by peeling one cell. The signal and
cell uniqueness identify the head. Each skipped cell contributes one
unit step to the location of the matching entry. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop} {e f i o x y a b t k : X}

private theorem hit_later (c : Cell Q e f a b t) (g : Hit Q e f x b) :
    Hit Q e f x t :=
  fun _ seen next => next _ _ _ c (g _ seen next)

variable (h : Three Q e f i)
include h

private theorem hit_first (c : Cell Q e f a b t) : Hit Q e f a t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact fun _ seen _ => seen _ _ _ c ((equal_high p r pr c.1.radial c.1.radial).mpr rfl)

private theorem hit_equal (g : EqualSignal Q e f x a e) : x=a := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨hx,ha⟩ := equal_inputs p g
  exact (equal_high p r pr hx ha).mp g

theorem hit_empty (ho : Origin Q o) : ¬ Hit Q e f x o :=
  fun g => g (fun v => ¬ Origin Q v) (fun _ _ _ c _ => c.fresh h)
    (fun _ _ _ c _ => c.fresh h) ho

theorem hit_cell (c : Cell Q e f a b t) :
    Hit Q e f x t ↔ x=a ∨ Hit Q e f x b := by
  constructor
  · intro g
    refine (g (fun u => Hit Q e f x u ∧
      ∀ v w, Cell Q e f v w u → x=v ∨ Hit Q e f x w) ?_ ?_).2 a b c
    · intro v w u d eq
      obtain rfl := hit_equal h eq
      exact ⟨hit_first h d,fun _ _ k => .inl (cell_injective h d k).1⟩
    · intro v w u d prev
      exact ⟨hit_later d prev.1,fun _ _ k => .inr ((cell_injective h d k).2 ▸ prev.1)⟩
  · rintro (rfl|g)
    · exact hit_first h c
    · exact hit_later c g

theorem hit_mark (g : Hit Q e f x t) : Mark Q e f x :=
  g (fun _ => Mark Q e f x) (fun _ _ _ c eq => (hit_equal h eq).symm ▸ c.1)
    (fun _ _ _ _ m => m)

private theorem ready_subset (g : Ready Q e f x y) : ∀ a, Hit Q e f a y → Hit Q e f a x := by
  refine g (fun v => ∀ a, Hit Q e f a v → Hit Q e f a x) ?_ ?_
  · exact fun _ ho _ k => False.elim (hit_empty h ho k)
  · intro a b t c seen prev u hu
    rcases (hit_cell h c).mp hu with rfl|later
    · exact seen
    · exact prev _ later

theorem ready_iff (g : Tape Q e f y) :
    Ready Q e f x y ↔ ∀ a, Hit Q e f a y → Hit Q e f a x := by
  refine ⟨ready_subset h,?_⟩
  refine g (fun u => (∀ a, Hit Q e f a u → Hit Q e f a x) → Ready Q e f x u) ?_ ?_
  · exact fun _ ho _ _ empty _ => empty _ ho
  · intro a b t _ prev c sub P empty next
    have tail := prev (fun _ k => sub _ (hit_later c k))
    exact next _ _ _ c (sub _ (hit_first h c)) (tail P empty next)

theorem ready_holds (g : Ready Q e f x y) {V : X → Prop} (p : Holds Q e f V x) :
    Holds Q e f V y :=
  fun _ m => p _ (ready_subset h g _ m)

theorem locate_hit (g : Locate Q e f t k x) : Hit Q e f x t :=
  g (fun v _ => Hit Q e f x v) (fun _ _ _ c _ => hit_first h c)
    (fun _ _ _ _ _ c _ prev => hit_later c prev)

theorem hit_locate (g : Hit Q e f x t) :
    ∃ k, Mark Q e f k ∧ Locate Q e f t k x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  refine g (fun u => ∃ k, Mark Q e f k ∧ Locate Q e f u k x) ?_ ?_
  · intro a b t c eq
    obtain rfl := hit_equal h eq
    exact ⟨o,Mark.zero ho,fun _ first _ => first _ _ _ c ho⟩
  · rintro a b t c ⟨k,m,prev⟩
    obtain ⟨v,step⟩ := p.sum_exists ho m.radial (.inl rfl)
    exact ⟨v,m.step step,fun P first next => next _ _ _ _ _ c step (prev P first next)⟩

#print axioms hit_empty
#print axioms hit_cell
#print axioms hit_mark
#print axioms ready_iff
#print axioms ready_holds
#print axioms locate_hit
#print axioms hit_locate
end Concise.NativeIncidenceDiagram.LocalBook.Axis
