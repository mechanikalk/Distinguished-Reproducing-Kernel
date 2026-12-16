import NativePolarCoordinates

/-! Swap the coordinates and negate the old first coordinate for a
quarter turn. Negating only the second coordinate gives a mirror.
The graphs preserve addition and their composites are related
without introducing any coordinate functions. -/
set_option genInjectivity false
set_option maxHeartbeats 2700000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid Plus Opposite AddPoint)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d o u v w : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r

theorem turn_exists (x : X) : ∃ y, Turn Q e f x y := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,b,hx⟩ := p.grid.cover x
  obtain ⟨c,hc⟩ := p.solve ho hx.1 (zero_axis ho)
  obtain ⟨y,hy⟩ := p.make b c hx.2.1 ((p.vertical ho).mpr hc).axes.2.1
  exact ⟨y,a,b,c,hx,⟨o,ho,hc⟩,hy⟩

theorem mirror_exists (x : X) : ∃ y, Mirror Q e f x y := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,b,hx⟩ := p.grid.cover x
  obtain ⟨c,hc⟩ := p.solve ho hx.2.1 (zero_axis ho)
  obtain ⟨y,hy⟩ := p.make a c hx.1 ((p.vertical ho).mpr hc).axes.2.1
  exact ⟨y,a,b,c,hx,⟨o,ho,hc⟩,hy⟩

theorem turn_grid (hx : Grid Q e f a b x) (h : Turn Q e f x y) :
    ∃ c, Opposite Q e f a c ∧ Grid Q e f b c y := by
  obtain ⟨_,_,c,g,hc,hy⟩ := h
  obtain ⟨rfl,rfl⟩ := p.point_labels r hx g
  exact ⟨c,hc,hy⟩

theorem mirror_grid (hx : Grid Q e f a b x) (h : Mirror Q e f x y) :
    ∃ c, Opposite Q e f b c ∧ Grid Q e f a c y := by
  obtain ⟨_,_,c,g,hc,hy⟩ := h
  obtain ⟨rfl,rfl⟩ := p.point_labels r hx g
  exact ⟨c,hc,hy⟩

omit r in
private theorem at_origin (ho : Origin Q o) (h : Opposite Q e f a b) : Plus Q e f a b o := by
  obtain ⟨_,ht,hp⟩ := h
  exact p.zero_unique ht ho ▸ hp

omit r in
private theorem opposite_unique (u : Opposite Q e f a b) (v : Opposite Q e f a c) : b=c := by
  obtain ⟨_,ho,h⟩ := u
  exact p.cancel ho h (p.at_origin ho v)

omit r in
theorem mirror_back (h : Mirror Q e f x y) : Mirror Q e f y x := by
  obtain ⟨a,b,c,hx,⟨o,ho,h⟩,hy⟩ := h
  exact ⟨a,c,b,hy,⟨o,ho,p.commute ho h⟩,hx⟩

theorem turn_square (ho : Origin Q o) (h : Turn Q e f x y) (k : Turn Q e f y z) :
    AddPoint Q e f x z o := by
  obtain ⟨_,_,_,hx,hc,hy⟩ := h
  obtain ⟨_,hd,hz⟩ := p.turn_grid r hy k
  exact ⟨_,_,_,_,_,_,hx,hz,p.at_origin ho hc,p.at_origin ho hd,p.on_axis (zero_axis ho) ho⟩

theorem mirror_turn (ho : Origin Q o) (hj : Turn Q e f x y) (hk : Mirror Q e f x z)
    (hkj : Mirror Q e f y u) (hjk : Turn Q e f z v) : AddPoint Q e f u v o := by
  obtain ⟨_,_,_,hx,hc,hy⟩ := hj
  obtain ⟨_,hd,hz⟩ := p.mirror_grid r hx hk
  obtain ⟨_,hu,g⟩ := p.mirror_grid r hy hkj
  obtain ⟨_,hv,k⟩ := p.turn_grid r hz hjk
  obtain rfl := p.opposite_unique hc hv
  exact ⟨_,_,_,_,_,_,g,k,p.at_origin ho hd,p.commute ho (p.at_origin ho hu),
    p.on_axis (zero_axis ho) ho⟩

include pr

theorem opposite_sum (hb : ¬ Box Q) (h : Plus Q e f a b c) (k : Plus Q e f u v w)
    (ha : Opposite Q e f a u) (hb' : Opposite Q e f b v) : Opposite Q e f c w := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,ht⟩ := p.sum_exists ho h.1 ((p.vertical ho).mpr k).axes.1
  have eq := p.add_assoc r pr hb (p.commute ho h) (p.at_origin ho ha) ht
    (p.plus_zero ((p.vertical ho).mpr h).axes.2.1 ho)
  exact ⟨o,ho,p.regroup r pr hb (eq ▸ ht) k (p.at_origin ho hb')⟩

theorem turn_add (hb : ¬ Box Q) (h : AddPoint Q e f x y z)
    (hx : Turn Q e f x u) (hy : Turn Q e f y v) (k : AddPoint Q e f u v w) :
    Turn Q e f z w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,gx,gy,ha,hb',gz⟩ := h
  obtain ⟨_,hu,gu⟩ := p.turn_grid r gx hx
  obtain ⟨_,hv,gv⟩ := p.turn_grid r gy hy
  obtain ⟨_,_,_,_,_,_,ku,kv,hc,hd,gw⟩ := k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gu ku
  obtain ⟨rfl,rfl⟩ := p.point_labels r gv kv
  obtain rfl := p.single ho hb' hc
  exact ⟨_,_,_,gz,p.opposite_sum r pr hb ha hd hu hv,gw⟩

theorem mirror_add (hb : ¬ Box Q) (h : AddPoint Q e f x y z)
    (hx : Mirror Q e f x u) (hy : Mirror Q e f y v) (k : AddPoint Q e f u v w) :
    Mirror Q e f z w := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,gx,gy,ha,hb',gz⟩ := h
  obtain ⟨_,hu,gu⟩ := p.mirror_grid r gx hx
  obtain ⟨_,hv,gv⟩ := p.mirror_grid r gy hy
  obtain ⟨_,_,_,_,_,_,ku,kv,hc,hd,gw⟩ := k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gu ku
  obtain ⟨rfl,rfl⟩ := p.point_labels r gv kv
  obtain rfl := p.single ho ha hc
  exact ⟨_,_,_,gz,p.opposite_sum r pr hb hb' hd hu hv,gw⟩

theorem turn_unique (hb : ¬ Box Q) (h : Turn Q e f x y) (k : Turn Q e f x z) : y=z := by
  obtain ⟨_,_,_,hx,hc,hy⟩ := h
  obtain ⟨_,hd,hz⟩ := p.turn_grid r hx k
  obtain rfl := p.opposite_unique hc hd
  exact p.grid_unique r pr hb hy hz

theorem mirror_unique (hb : ¬ Box Q) (h : Mirror Q e f x y) (k : Mirror Q e f x z) : y=z := by
  obtain ⟨_,_,_,hx,hc,hy⟩ := h
  obtain ⟨_,hd,hz⟩ := p.mirror_grid r hx k
  obtain rfl := p.opposite_unique hc hd
  exact p.grid_unique r pr hb hy hz

#print axioms turn_exists
#print axioms mirror_exists
#print axioms mirror_back
#print axioms turn_square
#print axioms mirror_turn
#print axioms opposite_sum
#print axioms turn_add
#print axioms mirror_add
#print axioms turn_unique
#print axioms mirror_unique
end Concise.NativeIncidenceDiagram.PencilMoves
