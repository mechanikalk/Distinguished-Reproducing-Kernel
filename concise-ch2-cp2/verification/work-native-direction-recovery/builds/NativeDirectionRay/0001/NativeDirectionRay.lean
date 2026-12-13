import NativeBasisDual

/-! On a ray through a unit vector, the diagonal of a point is the
scalar norm of its coefficient. For arbitrary vector representatives
a scaling gives a radial representative of the same row. -/
set_option genInjectivity false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open NativeIncidencePlane (Origin Radial Pairing Grid)
open Seed (ReciprocalPanel)
variable {X : Type} {Q : X → X → Prop} {e f i u t x y a b : X}
variable (p : ReciprocalPanel Q e f i)
include p

theorem unit_nonzero (u1 : Pairing Q e f u u e) : ¬ Origin Q u := by
  intro hu
  have eq := p.moves.pairing_unique p.reflection p.projection (p.zero_pair hu u) u1
  exact p.moves.unit_from_reflection p.reflection (eq ▸ hu)

theorem scale_unit (u1 : Pairing Q e f u u e) (sc : Scale Q e f t u x)
    (pair : Pairing Q e f x x a) : NormGraph Q e f t a ∧ (Origin Q a ↔ Origin Q x) := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  obtain ⟨_,xu⟩ := m.pairing_exists r s x u
  obtain rfl := (m.full_rays r s).single (m.gram_scale r s p.no_box sc u1 xu) (m.times_one r sc.1)
  obtain ⟨_,ct⟩ := m.conjugate_exists r sc.1
  have n := m.gram_scale r s p.no_box sc (p.hermitian xu ct) pair
  refine ⟨⟨_,ct,p.drawing_comm n⟩,?_,?_⟩
  · intro ha y hit
    have ht := (m.norm_zero r s ct n).mp ha
    obtain ⟨b,yu⟩ := m.pairing_exists r s y u
    exact ht b ((p.symmetric _ _).mpr ((p.probe_test sc yu).mpr ((p.symmetric x y).mp hit)))
  · intro hx
    exact m.pairing_unique r s (p.zero_pair hx x) pair ▸ hx

theorem unit_ray (u1 : Pairing Q e f u u e) (r : Radial Q u x)
    (pair : Pairing Q e f x x a) : ∃ t, NormGraph Q e f t a ∧ (Origin Q a ↔ Origin Q x) := by
  obtain ⟨t,sc⟩ := p.probe_scale (unit_nonzero p u1) r
  exact ⟨t,scale_unit p u1 sc pair⟩

theorem scale_same (sc : Scale Q e f t u x) (sy : Scale Q e f t u y) : SameRow Q x y := by
  intro z
  obtain ⟨_,zu⟩ := p.moves.pairing_exists p.reflection p.projection z u
  exact (p.symmetric x z).trans ((p.probe_test sc zu).symm.trans
    ((p.probe_test sy zu).trans (p.symmetric z y)))

theorem scale_ray (sc : Scale Q e f t u x) :
    ∃ y, SameRow Q x y ∧ Radial Q u y := by
  obtain ⟨y,sy,ry⟩ := p.probe_multiple u sc.1
  exact ⟨y,scale_same p sc sy,ry⟩

theorem scale_ray_nonunit (sc : Scale Q e f t u x) (ne : t≠e) : Radial Q u x := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  right
  rintro ⟨z,hz,hx⟩
  obtain ⟨v,g⟩ := m.pairing_exists r s u z
  obtain ⟨w,j⟩ := m.pairing_exists r s x z
  obtain ⟨o,ho,ev⟩ := (p.toPanel.edge g).mp hz
  obtain ⟨k,hk,ew⟩ := (p.toPanel.edge j).mp hx
  have eq := m.cancel ho ev (m.zero_unique hk ho ▸ ew)
  have nv : ¬ Origin Q v := by
    intro hv
    have eu := m.single ho (m.plus_zero (.inl rfl) hv) ev
    exact m.unit_from_reflection r (eu.symm ▸ ho)
  exact ne (m.right_cancel r s p.no_box nv (m.gram_scale r s p.no_box sc g j)
    (eq ▸ m.one_times (PencilMoves.gram_axis g)))

/-- The possible obstruction to literal radiality is the choice of a
representative at scale one. The universal form of the stronger claim
is exactly the stability of equality of point representatives. -/
theorem scale_ray_iff :
    (∀ {u t x}, ¬ Origin Q u → Scale Q e f t u x → Radial Q u x) ↔ StableEquality X := by
  obtain ⟨_,m,r,s⟩ := p.toPanel
  apply Iff.trans _ (m.stable_iff_grid r s p.no_box).symm
  constructor
  · intro ray a b x y gx gy
    rcases m.origin_split r gx.2.1 with hb|nb
    · exact (m.grid.strip _ _ _ hb gx).trans (m.grid.strip _ _ _ hb gy).symm
    have nx : ¬ Origin Q x := by
      intro hx
      exact nb ((m.point_labels r (m.on_axis (PencilMoves.zero_axis hx) hx) gx).2 ▸ hx)
    have sc : Scale Q e f e x y :=
      ⟨.inl rfl,a,b,a,b,gx,m.one_times gx.1,m.one_times gx.2.1,gy⟩
    rcases ray nx sc with eq|apart
    · exact eq
    have rows := (m.row_labels r s p.no_box gx gy).mpr ⟨rfl,rfl⟩
    exact False.elim (nx (fun z hit => apart ⟨z,hit,(rows _).mp hit⟩))
  · intro single u t x _ sc
    rcases m.axis_split r sc.1 (.inl rfl) with eq|ne
    · subst t
      obtain ⟨_,_,_,_,_,gu,ma,mb,gx⟩ := sc
      obtain rfl := (m.full_rays r s).single ma (m.one_times gu.1)
      obtain rfl := (m.full_rays r s).single mb (m.one_times gu.2.1)
      exact .inl (single gu gx)
    · exact scale_ray_nonunit p sc ne

#print axioms unit_nonzero
#print axioms scale_unit
#print axioms unit_ray
#print axioms scale_same
#print axioms scale_ray
#print axioms scale_ray_nonunit
#print axioms scale_ray_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
