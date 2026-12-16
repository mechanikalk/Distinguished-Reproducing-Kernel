import NativePolarRight

/-! Recover all incidences from their pairing. Two intercepts give a
chord meeting each prescribed column. Every point on that chord has
pairing equal to the opposite unit. Conversely the second conjugate
factor cancels, so the pairing recovers the chord height. All cases
are tested on the marked radial. -/
set_option genInjectivity false
set_option maxHeartbeats 2900000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Grid Plus Times Conjugate Opposite Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d o u v w m C D : X}

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
include p r

/-- Translate to the unit. The radial test distinguishes equality
with the unit from absence of any shared incidence with it. -/
theorem origin_split (hx : Radial Q e x) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  obtain ⟨a,ha⟩ := p.sum_exists ho er hx
  rcases ha.1 with eq|none
  · exact .inl (p.cancel ho (p.plus_zero er ho) (eq.symm ▸ ha) ▸ ho)
  · intro hz
    exact p.unit_from_reflection r (fun t hit => none ⟨t,hit,
      (p.single ho ha (p.plus_zero er hz)).symm ▸ hit⟩)

private theorem star_origin (h : Conjugate Q e f x y) : Origin Q x ↔ Origin Q y := by
  obtain ⟨g,_,_,eq⟩ := p.conj_map r
  exact eq h ▸ g.origin x

private theorem opposite_at (ho : Origin Q o) (hm : Opposite Q e f e m) :
    Plus Q e f e m o := by
  obtain ⟨_,hz,h⟩ := hm
  exact p.zero_unique hz ho ▸ h

omit r in
private theorem axis_target (ha : Radial Q e a) (hx : Grid Q e f c d x) (h : Q a c) :
    Q a x :=
  p.grid.reverse _ _ ha ((hx.2.2.1 a ha).mp (p.grid.reverse _ _ hx.1 h))

omit r in
private theorem vertical_edge (ho : Origin Q o) (hx : Grid Q e f o b x)
    (hy : Grid Q e f c d y) (h : Q b d) : Q x y := by
  obtain ⟨t,ht⟩ := p.make d c hy.2.1 hy.1
  exact p.grid.swap _ _ _ _ _ _ _ _ (p.on_axis hx.2.1 ho) ht hx hy (.inl ho)
    (p.axis_target hx.2.1 ht h)

include pr

private theorem radial_pair (hx : Radial Q e x) (hy : Conjugate Q e f y C)
    (ht : Times Q e f x C z) : Q x y ↔ Opposite Q e f e z := by
  refine ⟨fun q => ?_,fun h => (hy.2.2 _ hx).mpr ⟨_,ht,h⟩⟩
  obtain ⟨_,u,g⟩ := (hy.2.2 _ hx).mp q
  exact (p.full_rays r pr).single u ht ▸ g

private theorem empty_factor (ht : Times Q e f a b c) (h : Origin Q a ∨ Origin Q b) :
    Origin Q c := by
  intro t hit
  have f := p.factors_nonzero r pr ht (fun hz => hz t hit)
  exact h.elim f.1 f.2

include hb

private theorem vertical_source (ho : Origin Q o) (hx : Grid Q e f o b x)
    (hy : Grid Q e f c d y) (nc : ¬ Origin Q c) : Q x y ↔ Q b d := by
  refine ⟨fun edge => ?_,p.vertical_edge ho hx hy⟩
  have nb : ¬ Origin Q b := fun h => ho _ (p.grid.strip _ _ _ h hx ▸ edge)
  obtain ⟨s,hs,cs⟩ := p.radial_hit r pr hy.1 nc
  obtain ⟨v,hv,bv⟩ := p.radial_hit r pr hx.2.1 nb
  obtain ⟨Y,hY⟩ := p.make c v hy.1 hv
  have sc := p.grid.reverse _ _ hs cs
  have ne : x≠s := by
    intro eq
    have h := (p.point_labels r (eq ▸ hx : Grid Q e f o b s) (p.on_axis hs ho)).2
    exact nb (h.symm ▸ ho)
  suffices v=d from this ▸ bv
  apply p.axis_stable r hv hy.2.1
  intro diff
  exact hb ⟨x,s,y,Y,ne,fun eq => diff (p.point_labels r hY (eq ▸ hy)).2,
    edge,p.axis_target hs hy sc,p.vertical_edge ho hx hY bv,p.axis_target hs hY sc⟩

#print axioms origin_split
#print axioms vertical_source
end PencilMoves
end Concise.NativeIncidenceDiagram
