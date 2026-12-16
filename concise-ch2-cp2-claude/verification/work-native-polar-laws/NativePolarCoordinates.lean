import NativePolarRight

/-! Addition of points in the marked grid. Associativity and the
inverse action preserve the specified output point. These relational
laws do not require a choice of representatives or a scalar model. -/
set_option genInjectivity false
set_option maxHeartbeats 2700000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Grid Plus AddPoint)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d o u v : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r

theorem point_add (x y : X) : ∃ z, AddPoint Q e f x y z := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  obtain ⟨_,_,hy⟩ := p.grid.cover y
  obtain ⟨_,hu⟩ := p.sum_exists ho hx.1 hy.1
  obtain ⟨_,hv⟩ := p.sum_exists ho hx.2.1 hy.2.1
  obtain ⟨z,hz⟩ := p.make _ _ hu.1 hv.1
  exact ⟨z,_,_,_,_,_,_,hx,hy,hu,hv,hz⟩

theorem point_solve (x z : X) : ∃ y, AddPoint Q e f x y z := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  obtain ⟨_,_,hz⟩ := p.grid.cover z
  obtain ⟨_,hu⟩ := p.solve ho hx.1 hz.1
  obtain ⟨_,hv⟩ := p.solve ho hx.2.1 hz.2.1
  obtain ⟨y,hy⟩ := p.make _ _ ((p.vertical ho).mpr hu).axes.2.1 ((p.vertical ho).mpr hv).axes.2.1
  exact ⟨y,_,_,_,_,_,_,hx,hy,hu,hv,hz⟩

omit r in
theorem point_zero (ho : Origin Q o) (x : X) : AddPoint Q e f o x x := by
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  exact ⟨_,_,_,_,_,_,p.on_axis (zero_axis ho) ho,hx,p.commute ho (p.plus_zero hx.1 ho),
    p.commute ho (p.plus_zero hx.2.1 ho),hx⟩

theorem point_comm (h : AddPoint Q e f x y z) : AddPoint Q e f y x z := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,hx,hy,hu,hv,hz⟩ := h
  exact ⟨_,_,_,_,_,_,hy,hx,p.commute ho hu,p.commute ho hv,hz⟩

include pr

theorem regroup (hb : ¬ Box Q) (hxy : Plus Q e f x y a) (hyz : Plus Q e f y z b)
    (h : Plus Q e f a z c) : Plus Q e f x b c := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,k⟩ := p.sum_exists ho ((p.vertical ho).mpr hxy).axes.1 hyz.1
  exact (p.add_assoc r pr hb hxy hyz h k).symm ▸ k

theorem point_assoc (hb : ¬ Box Q) (hxy : AddPoint Q e f x y a)
    (hyz : AddPoint Q e f y z b) (h : AddPoint Q e f a z c) : AddPoint Q e f x b c := by
  obtain ⟨_,_,_,_,_,_,gx,gy,ha,ha',ga⟩ := hxy
  obtain ⟨_,_,_,_,_,_,ky,gz,hb₁,hb₂,gb⟩ := hyz
  obtain ⟨_,_,_,_,_,_,ka,kz,hc,hc',gc⟩ := h
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy ky
  obtain ⟨rfl,rfl⟩ := p.point_labels r ga ka
  obtain ⟨rfl,rfl⟩ := p.point_labels r gz kz
  exact ⟨_,_,_,_,_,_,gx,gb,p.regroup r pr hb ha hb₁ hc,p.regroup r pr hb ha' hb₂ hc',gc⟩

theorem point_inverse (hb : ¬ Box Q) (ho : Origin Q o) (x : X) :
    ∃ y, AddPoint Q e f x y o ∧ AddPoint Q e f y x o ∧
      ∀ u v, AddPoint Q e f x u v ↔ AddPoint Q e f y v u := by
  obtain ⟨y,h⟩ := p.point_solve r x o
  have k := p.point_comm r h
  exact ⟨y,h,k,fun u v => ⟨fun g => p.point_assoc r pr hb k g (p.point_zero ho u),
    fun g => p.point_assoc r pr hb h g (p.point_zero ho v)⟩⟩

/-- Distinct representatives would share both an axial and a vertical
target. In the zero column use a second target in the unit column. -/
theorem grid_not_distinct (hb : ¬ Box Q) (hx : Grid Q e f a b x)
    (hy : Grid Q e f a b y) : ¬ x≠y := by
  intro ne
  have bn : ¬ Origin Q b := fun h => ne
    ((p.grid.strip _ _ _ h hx).trans (p.grid.strip _ _ _ h hy).symm)
  obtain ⟨v,hv,bv⟩ := p.radial_hit r pr hx.2.1 bn
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨V,hV⟩ := p.make o v (zero_axis ho) hv
  obtain ⟨_,ht⟩ := p.make b a hx.2.1 hx.1
  have hit {z : X} (hz : Grid Q e f a b z) : Q z V :=
    (p.grid.vertical_probe hz ht ho (p.on_axis hv ho) hV).mp bv
  have az : Origin Q a := by
    intro z hz
    obtain ⟨u,hu,au⟩ := p.radial_hit r pr hx.1 (fun g => g z hz)
    have nd : u≠V := by
      rintro rfl
      have empty : Origin Q v := (p.point_labels r (p.on_axis hu ho) hV).2 ▸ ho
      exact empty b (p.grid.reverse _ _ hv bv)
    exact hb ⟨x,y,u,V,ne,nd,(hx.2.2.1 _ hu).mp au,(hy.2.2.1 _ hu).mp au,hit hx,hit hy⟩
  have er : Radial Q e e := .inl rfl
  obtain ⟨W,hW⟩ := p.make e v er hv
  obtain ⟨T,hT⟩ := p.make v e hv er
  have bt := p.grid.reverse _ _ hx.2.1 ((hT.2.2.1 b hx.2.1).mp (p.grid.reverse _ _ hv bv))
  have other {z : X} (g : Grid Q e f a b z) : Q z W :=
    p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis hx.2.1 az) hT g hW (.inl az) bt
  have nd : V≠W := by
    rintro rfl
    exact p.unit_from_reflection r ((p.point_labels r hV hW).1 ▸ ho)
  exact hb ⟨x,y,V,W,ne,nd,hit hx,hit hy,other hx,other hy⟩

theorem grid_unique (hb : ¬ Box Q) (hx : Grid Q e f a b x)
    (hy : Grid Q e f a b y) : x=y :=
  Classical.byContradiction (p.grid_not_distinct r pr hb hx hy)

theorem point_unique (hb : ¬ Box Q) (h : AddPoint Q e f x y u)
    (k : AddPoint Q e f x y v) : u=v := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,gx,gy,ha,hb',gu⟩ := h
  obtain ⟨_,_,_,_,_,_,kx,ky,hc,hd,gv⟩ := k
  obtain ⟨rfl,rfl⟩ := p.point_labels r gx kx
  obtain ⟨rfl,rfl⟩ := p.point_labels r gy ky
  obtain rfl := p.single ho ha hc
  obtain rfl := p.single ho hb' hd
  exact p.grid_unique r pr hb gu gv

#print axioms point_add
#print axioms point_solve
#print axioms point_zero
#print axioms point_comm
#print axioms point_assoc
#print axioms point_inverse
#print axioms grid_not_distinct
#print axioms grid_unique
#print axioms point_unique
end Concise.NativeIncidenceDiagram.PencilMoves
