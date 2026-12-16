import NativeReplaySolution

/-! Incidence tests on grid labels. A diagonal parallel and a ray through
the origin are both comparisons of two grid points. All transports are
relations, so a choice of coordinates or permutation is unnecessary. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times ChartMap)
variable {X : Type} {Q : X → X → Prop} {e f a b c d o u v : X}

/-- The diagonal pencil does not distinguish the two grid points. -/
def Across (Q : X → X → Prop) (e f a b c d : X) :=
  ∃ x y k, Grid Q e f a b x ∧ Grid Q e f c d y ∧ Corner Q e f k ∧ Same Q k x y

def RayPair (Q : X → X → Prop) (e f a b c d : X) :=
  ∃ x y, Grid Q e f a b x ∧ Grid Q e f c d y ∧ Radial Q x y

/-- Every diagonal parallel cuts every column exactly once in height.
Transposing either grid point leaves the diagonal comparison invariant. -/
structure Transversal (Q : X → X → Prop) (e f : X) : Prop where
  cross : ∀ a b c, Radial Q e a → Radial Q e b → Radial Q e c →
    ∃ d, ∀ t, Across Q e f a b c t ↔ t=d
  flip : ∀ a b c d, Across Q e f a b c d → Across Q e f a b d c

/-- A vertical motion, common to all columns, raises the zero row to
the marked row and carries diagonal parallels into diagonal parallels.
No inverse, uniqueness or iteration law is imposed. -/
def Rise (Q : X → X → Prop) (e f : X) :=
  ∃ U : X → X → Prop, (∀ o, Origin Q o → U o e) ∧
    (∀ a, Radial Q e a → ∃ b, U a b) ∧
    ∀ a b c d u v, Across Q e f a b c d → U b u → U d v → Across Q e f a u c v

/-- Project onto the vertical axis along a diagonal parallel, keep
the old column and take the projected height. Test this motion only
on rays meeting the marked column. -/
def Shear (Q : X → X → Prop) (e f : X) :=
  ∀ o b c d u v, Origin Q o → Across Q e f e b o u → Across Q e f c d o v →
    RayPair Q e f e b c d → RayPair Q e f e u c v

structure PencilMoves (Q : X → X → Prop) (e f : X) : Prop where
  grid : LeanPencils Q e f
  diagonal : Transversal Q e f
  rise : Rise Q e f
  shear : Shear Q e f

theorem Across.reverse (h : Across Q e f a b c d) : Across Q e f c d a b := by
  obtain ⟨x,y,k,hx,hy,hk,hs⟩ := h
  exact ⟨y,x,k,hy,hx,hk,fun w hw => (hs w hw).symm⟩

theorem Across.axes (h : Across Q e f a b c d) :
    Radial Q e a ∧ Radial Q e b ∧ Radial Q e c ∧ Radial Q e d := by
  obtain ⟨_,_,_,hx,hy,_⟩ := h
  exact ⟨hx.1,hx.2.1,hy.1,hy.2.1⟩

namespace PencilMoves
variable (p : PencilMoves Q e f)

theorem zero_axis (ho : Origin Q o) : Radial Q e o :=
  .inr (fun ⟨z,_,h⟩ => ho z h)

include p

theorem make (a b : X) (ha : Radial Q e a) (hb : Radial Q e b) :
    ∃ x, Grid Q e f a b x := by
  obtain ⟨d,h⟩ := p.diagonal.cross a b a ha hb ha
  obtain ⟨x,_,_,hx,_⟩ := (h d).mpr rfl
  exact ⟨x,hx⟩

theorem on_axis (ha : Radial Q e a) (ho : Origin Q o) : Grid Q e f a o a := by
  obtain ⟨x,hx⟩ := p.make _ _ ha (zero_axis ho)
  exact (p.grid.strip _ _ _ ho hx) ▸ hx

theorem zero_unique (hu : Origin Q u) (hv : Origin Q v) : u=v :=
  p.grid.strip_eq (fun w _ => ⟨fun h => False.elim (hv w h),fun h => False.elim (hu w h)⟩)
    (zero_axis hv) hu (p.on_axis (zero_axis hu) hu)

theorem last (h : Across Q e f a b c u) (g : Across Q e f a b c v) : u=v := by
  obtain ⟨d,hd⟩ := p.diagonal.cross a b c h.axes.1 h.axes.2.1 h.axes.2.2.1
  exact ((hd _).mp h).trans ((hd _).mp g).symm

theorem horizontal (ho : Origin Q o) :
    Across Q e f a b c o ↔ Plus Q e f a b c := by
  constructor
  · rintro ⟨x,y,k,hx,hy,hk,hs⟩
    exact ⟨hy.1,x,k,hx,hk,(p.grid.strip _ _ _ ho hy) ▸ hs⟩
  · rintro ⟨hc,x,k,hx,hk,hs⟩
    exact ⟨x,c,k,hx,p.on_axis hc ho,hk,hs⟩

theorem vertical (ho : Origin Q o) :
    Across Q e f a b o c ↔ Plus Q e f a b c :=
  (Iff.intro (p.diagonal.flip a b o c) (p.diagonal.flip a b c o)).trans (p.horizontal ho)

theorem commute (ho : Origin Q o) (h : Plus Q e f a b c) : Plus Q e f b a c :=
  (p.vertical ho).mp (Across.reverse (p.diagonal.flip _ _ _ _ ((p.vertical ho).mpr h).reverse))

theorem sum_exists (ho : Origin Q o) (ha : Radial Q e a) (hb : Radial Q e b) :
    ∃ c, Plus Q e f a b c := by
  obtain ⟨c,hc⟩ := p.diagonal.cross a b o ha hb (zero_axis ho)
  exact ⟨c,(p.vertical ho).mp ((hc c).mpr rfl)⟩

theorem plus_zero (ha : Radial Q e a) (ho : Origin Q o) : Plus Q e f a o a := by
  obtain ⟨_,_,_,k,_,_,hk,_⟩ := p.sum_exists ho ha (zero_axis ho)
  exact ⟨ha,a,k,p.on_axis ha ho,hk,fun _ _ => Iff.rfl⟩

theorem single (ho : Origin Q o) (h : Plus Q e f a b u) (g : Plus Q e f a b v) : u=v :=
  p.last ((p.vertical ho).mpr h) ((p.vertical ho).mpr g)

theorem cancel (ho : Origin Q o) (h : Plus Q e f a u c) (g : Plus Q e f a v c) : u=v :=
  p.last ((p.vertical ho).mpr h).reverse ((p.vertical ho).mpr g).reverse

theorem solve (ho : Origin Q o) (ha : Radial Q e a) (hc : Radial Q e c) :
    ∃ b, Plus Q e f a b c := by
  obtain ⟨b,hb⟩ := p.diagonal.cross o c a (zero_axis ho) hc ha
  exact ⟨b,(p.vertical ho).mp ((hb b).mpr rfl).reverse⟩

theorem exact_sum (ho : Origin Q o) (h : Plus Q e f a b c) : StepSum Q e f a b c :=
  ⟨fun _ => ⟨fun t => p.single ho t h,fun he => he.symm ▸ h⟩,
   fun _ => ⟨fun t => p.cancel ho t h,fun he => he.symm ▸ h⟩⟩

/-- The motion is forced to be the successor on the entire axis. -/
theorem motion (ho : Origin Q o) {U : X → X → Prop} (h0 : U o e)
    (hU : ∀ a b c d u v, Across Q e f a b c d → U b u → U d v → Across Q e f a u c v)
    (ha : Radial Q e a) (h : U a u) : Plus Q e f a e u := by
  have t := hU _ _ _ _ _ _ ((p.vertical ho).mpr (p.plus_zero ha ho)) h0 h
  have hu := t.axes.2.2.2
  obtain ⟨z,hz⟩ := p.sum_exists ho ha (.inl rfl)
  -- Compare with the known projection onto the zero column.
  have eq := p.last t ((p.vertical ho).mpr hz)
  exact eq.symm ▸ hz

theorem transport (ho : Origin Q o) (h : Plus Q e f a b c)
    (hb : Plus Q e f b e u) (hc : Plus Q e f c e v) : Plus Q e f a u v := by
  obtain ⟨U,h0,allU,shift⟩ := p.rise
  have g := (p.vertical ho).mpr h
  obtain ⟨t,ht⟩ := allU _ g.axes.2.1
  obtain ⟨w,hw⟩ := allU _ h.1
  have et := p.single ho (p.motion ho (h0 o ho) shift g.axes.2.1 ht) hb
  have ew := p.single ho (p.motion ho (h0 o ho) shift h.1 hw) hc
  exact (p.vertical ho).mp (shift _ _ _ _ _ _ g (et ▸ ht) (ew ▸ hw))

end PencilMoves

#print axioms PencilMoves
#print axioms PencilMoves.exact_sum
#print axioms PencilMoves.transport
end Concise.NativeIncidenceDiagram
