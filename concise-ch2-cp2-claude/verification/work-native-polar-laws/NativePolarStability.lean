import NativePolarCoordinates
import NativePolarEdge

/-! Identify exactly the passage from agreement of labels to equality
of arbitrary point representatives. On the radial, even the positive
alternative between equality and inequality follows from the tests. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid AddPoint)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b o : X}

def StableEquality (X : Type) := ∀ x y : X, (¬ x≠y) → x=y

def UniqueGrid (Q : X → X → Prop) (e f : X) :=
  ∀ {a b x y}, Grid Q e f a b x → Grid Q e f a b y → x=y

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r

theorem axis_split (hx : Radial Q e x) (hy : Radial Q e y) : x=y ∨ x≠y := by
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨d,hd⟩ := p.solve ho hx hy
  rcases p.origin_split r ((p.vertical ho).mpr hd).axes.2.1 with hz|hn
  · exact .inl (p.single ho (p.plus_zero hx hz) hd)
  · exact .inr (fun h => hn ((p.cancel ho (p.plus_zero hx ho) (h.symm ▸ hd)) ▸ ho))

theorem stable_of_grid (unique : UniqueGrid Q e f) : StableEquality X := by
  intro x y h
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  obtain ⟨_,_,hy⟩ := p.grid.cover y
  have a := p.axis_stable r hx.1 hy.1 (fun ne => h (fun eq => ne (p.point_labels r (eq ▸ hx) hy).1))
  have b := p.axis_stable r hx.2.1 hy.2.1 (fun ne => h (fun eq => ne (p.point_labels r (eq ▸ hx) hy).2))
  exact unique (a ▸ b ▸ hx) hy

theorem grid_iff_zero_unique (ho : Origin Q o) :
    UniqueGrid Q e f ↔ ∀ x y, AddPoint Q e f o x y → x=y := by
  constructor
  · rintro unique x y ⟨_,_,_,_,_,_,g,hx,u,v,hy⟩
    obtain ⟨rfl,rfl⟩ := p.point_labels r (p.on_axis (zero_axis ho) ho) g
    obtain rfl := p.single ho (p.commute ho (p.plus_zero hx.1 ho)) u
    obtain rfl := p.single ho (p.commute ho (p.plus_zero hx.2.1 ho)) v
    exact unique hx hy
  · intro h _ _ x y hx hy
    exact h x y ⟨_,_,_,_,_,_,p.on_axis (zero_axis ho) ho,hx,
      p.commute ho (p.plus_zero hx.1 ho),p.commute ho (p.plus_zero hx.2.1 ho),hy⟩

include pr

theorem stable_iff_grid (hb : ¬ Box Q) : StableEquality X ↔ UniqueGrid Q e f :=
  ⟨fun s _ _ _ _ hx hy => s _ _ (p.grid_not_distinct r pr hb hx hy),p.stable_of_grid r⟩

theorem stable_iff_add (hb : ¬ Box Q) :
    StableEquality X ↔ ∀ {x y u v}, AddPoint Q e f x y u → AddPoint Q e f x y v → u=v := by
  obtain ⟨o,ho⟩ := r.origin
  constructor
  · rintro s _ _ _ _ ⟨_,_,_,_,_,_,gx,gy,ha,hb',gu⟩ ⟨_,_,_,_,_,_,kx,ky,hc,hd,gv⟩
    obtain ⟨rfl,rfl⟩ := p.point_labels r gx kx
    obtain ⟨rfl,rfl⟩ := p.point_labels r gy ky
    obtain rfl := p.single ho ha hc
    obtain rfl := p.single ho hb' hd
    exact (p.stable_iff_grid r pr hb).mp s gu gv
  · intro single
    exact p.stable_of_grid r ((p.grid_iff_zero_unique r ho).mpr
      (fun x _ => single (p.point_zero ho x)))

#print axioms axis_split
#print axioms stable_of_grid
#print axioms grid_iff_zero_unique
#print axioms stable_iff_grid
#print axioms stable_iff_add
end PencilMoves
end Concise.NativeIncidenceDiagram
