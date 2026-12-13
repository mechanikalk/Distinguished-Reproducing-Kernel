import NativePencilOrbitPlane

/-! The compact normalization uses the origin row and the marked column only. Reflection of the form at zero identifies the row whose output must be silent. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Grid Same Corner)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w o a b : X}
variable {K : X → X → X → Prop}

open AreaLaw
open NativeIncidencePlane (Plus Opposite)
variable (p : Spine Q e f o)
include p

theorem Spine.unit_pair (rx : Radial Q e x) : Projective.pairing Q e x e x := by
  refine ⟨rx,?_⟩
  rintro s v ⟨rs,_,w,d,ds,dw,rows⟩
  have eq := p.incidence.unique p.origin rs (d.ray dw) (d.compatible p.unit ident ds dw)
  have ev : v = w := p.axis (d.ray dw) (fun t => (rows t).symm)
  rw [eq,ev]

theorem Spine.unit_form (a : Plus Q e f e x y) : Projective.form Q e true x e y := by
  have g := (p.incidence.projective_plus p.moves _ _ _).mpr a
  exact ⟨x,p.unit_pair g.2.1,g⟩

theorem Spine.origin_form (y : X) : Projective.form Q e true o y e := by
  have m := Seed.moves p.incidence p.moves
  have pair : Projective.pairing Q e o y o :=
    ⟨zero_axis p.origin,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩
  exact ⟨o,pair,(p.incidence.projective_plus p.moves _ _ _).mpr
    (m.plus_zero (.inl rfl) p.origin)⟩

theorem Spine.compact_row (row : ∀ y, ∃ z, K o y z) (column : ∀ x, ∃ z, K x e z)
    (mirror : Reflects Q e f K true) : ∃ w, ConstantRow K o w := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨v,add⟩ := m.solve p.origin re (zero_axis p.origin)
  obtain ⟨x,sub⟩ := m.solve p.origin re
    ((p.incidence.projective_plus p.moves _ _ _).mpr add).2.1
  obtain ⟨z,k⟩ := column x
  have eq {y w} (g : K o y w) : Plus Q e f z w o := by
    obtain ⟨_,h,l⟩ := mirror _ _ _ _ _ _ _ _ (p.unit_form sub) (p.origin_form y)
      ⟨_,p.origin,m.commute p.origin add⟩ k g
    exact p.pin h ▸ l
  obtain ⟨w,kw⟩ := row e
  refine ⟨w,fun y => ?_⟩
  obtain ⟨u,ku⟩ := row y
  exact m.cancel p.origin (eq ku) (eq kw) ▸ ku

theorem Spine.compact_zero (mirror : Reflects Q e f K true)
    (torsion : ∀ {z}, Opposite Q e f z z → Origin Q z)
    (add : Plus Q e f e x o) (k : K x e z) : z=o := by
  have m := Seed.moves p.incidence p.moves
  have form := p.unit_form add
  exact p.pin (torsion (mirror _ _ _ _ _ _ _ _ form form
    ⟨_,p.origin,m.plus_zero (zero_axis p.origin) p.origin⟩ k k))

theorem Spine.anchor_from_column (edge : ∀ x, KernelEdges K x e → Q x e)
    (row : ∀ y, ∃ z, K o y z) (column : ∀ x, ∃ z, K x e z)
    (mirror : Reflects Q e f K true)
    (torsion : ∀ {z}, Opposite Q e f z z → Origin Q z) : Anchor Q e := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨x,add⟩ := m.solve p.origin (a:=e) (.inl rfl) (zero_axis p.origin)
  obtain ⟨w,h⟩ := p.compact_row row column mirror
  obtain ⟨z,k⟩ := column x
  have g := (p.incidence.projective_plus p.moves _ _ _).mpr (m.commute p.origin add)
  exact ⟨o,x,p.origin,g.1,g.2.2.2,edge x ⟨o,w,p.compact_zero mirror torsion add k ▸ k,h⟩⟩

theorem Spine.compact_anchor (edge : Equivalent Q (KernelEdges K))
    (total : ∀ x y, ∃ z, K x y z) (mirror : Reflects Q e f K true)
    (torsion : ∀ {z}, Opposite Q e f z z → Origin Q z) : Anchor Q e :=
  p.anchor_from_column (fun x => (edge x e).mpr) (total o) (fun x => total x e) mirror torsion

#print axioms Spine.unit_pair
#print axioms Spine.unit_form
#print axioms Spine.origin_form
#print axioms Spine.compact_row
#print axioms Spine.compact_zero
#print axioms Spine.anchor_from_column
#print axioms Spine.compact_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
