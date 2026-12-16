import NativeCodeSolution

/-! A vertical point of any specified height can be chosen on the
radial of a given vertical point. At equal heights reuse that point.
At unequal heights a shared probe would contradict uniqueness of the
radial neighbour of the probe's second coordinate. Only scalar labels
are compared, so no equality test for general points is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Same)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i o t g a b c d x y v z : X}

theorem height_probe (h : Three Q e f i) (ho : Origin Q o)
    (gx : Grid Q e f a b x) (gz : Grid Q e f o v z) : Q b v ↔ Q x z := by
  have p := h.ground.2.moves
  obtain ⟨_,flip⟩ := p.make _ _ gx.2.1 gx.1
  exact p.grid.vertical_probe gx flip ho (p.on_axis gz.2.1 ho) gz

theorem height_radial (h : Three Q e f i) (ho : Origin Q o)
    (gg : Grid Q e f o t g) (hv : Radial Q e v) :
    ∃ z, Grid Q e f o v z ∧ Radial Q g z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  rcases p.axis_split r gg.2.1 hv with eq|ne
  · exact ⟨g,eq ▸ gg,.inl rfl⟩
  · obtain ⟨z,gz⟩ := p.make _ _ (zero_axis ho) hv
    refine ⟨z,gz,.inr ?_⟩
    rintro ⟨w,gw,zw⟩
    obtain ⟨_,_,grid⟩ := p.grid.cover w
    have wt := (height_probe h ho grid gg).mpr ((h.symmetric _ _).mp gw)
    have wv := (height_probe h ho grid gz).mpr ((h.symmetric _ _).mp zw)
    exact ne (p.radial_neighbor r (p.full_rays r s) grid.2.1 gg.2.1 hv wt wv)

theorem height_equal_all (h : Three Q e f i) (ho : Origin Q o)
    (gg : Grid Q e f o t g) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (same : Same Q g x y) : b=d := by
  have p := h.ground.2.moves
  apply p.grid.strip_eq _ gy.2.1 ho (p.on_axis gx.2.1 ho)
  intro v hv
  obtain ⟨z,gz,rz⟩ := height_radial h ho gg hv
  exact (height_probe h ho gy gz).trans
    ((same z rz).symm.trans (height_probe h ho gx gz).symm)

theorem height_equal (h : Three Q e f i) (ho : Origin Q o) (gg : Grid Q e f o t g)
    (_nt : ¬ Origin Q t) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (same : Same Q g x y) : b=d :=
  height_equal_all h ho gg gx gy same

#print axioms height_probe
#print axioms height_radial
#print axioms height_equal_all
#print axioms height_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile
