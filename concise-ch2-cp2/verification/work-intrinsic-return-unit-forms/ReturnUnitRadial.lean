import ReturnUnitAffine

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

/-- Measurability is exactly non-nullity of both representatives. -/
theorem mg_valid (st : Start Q e f o)
    (xx : mg_affine Q e f s x x u) (yy : mg_affine Q e f s y y v) :
    (¬ Origin Q u ∧ ¬ Origin Q v) ↔
    ∃ q t, mg_measure Q e f s x y q t ∧
      (∀ a b, mg_measure Q e f s x y a b → a=q ∧ b=t) ∧
      Plus Q e f q t e ∧ Adjoint Q e f q q ∧ Adjoint Q e f t t ∧
      (Origin Q t ↔ mg_affine Q e f s x y o) := by
  have p := st.1.spine
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨c,d,h⟩ := p.cover y
  have va : hg_vector Q e (e,a,b) := ⟨.inl rfl,g.1,g.2.1⟩
  have vb : hg_vector Q e (e,c,d) := ⟨.inl rfl,h.1,h.2.1⟩
  have dom := mg_domain p (cx_ab st) va vb ((mg_lift p g g).mpr xx) ((mg_lift p h h).mpr yy)
  refine dom.trans ⟨?_,?_⟩
  · rintro ⟨q,t,m,one,k,l,r,z⟩
    exact ⟨q,t,(mg_metric st g h).mpr m,fun _ _ i => one _ _ ((mg_metric st g h).mp i),
      k,l,r,z.trans (mg_lift p g h)⟩
  rintro ⟨q,t,m,one,k,l,r,z⟩
  exact ⟨q,t,(mg_metric st g h).mp m,fun _ _ i => one _ _ ((mg_metric st g h).mpr i),
    k,l,r,z.trans (mg_lift p g h).symm⟩

theorem mg_zero_value (p : Spine Q e f o) (hit : Projective.pairing Q e x y o) :
    mg_affine Q e f s x y e :=
  ⟨o,hit,o,p.times_zero_right (product_axes s.property).1,
    (Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin⟩

theorem mg_origin (p : Spine Q e f o) (s : mg_side Q e f) (x : X) :
    mg_affine Q e f s x o e ∧ mg_affine Q e f s o x e := by
  obtain ⟨u,_,h,_⟩ := pair_value p o x
  have m := pair_origin p x
  have eq := adjoint_unique p (pair_hermitian p m h) (adjoint_zero p)
  exact ⟨mg_zero_value p m,mg_zero_value p (eq ▸ h)⟩

/-- At the origin the retained fraction is the reciprocal of the
    diagonal value, so that the measurement determines that value. -/
theorem mg_radial (p : Spine Q e f o) (xx : mg_affine Q e f s x x u) :
    mg_measure Q e f s x o q t ↔
      ¬ Origin Q u ∧ Plus Q e f t q e ∧ Times Q e f t u e := by
  have a := (mg_origin p s o).1
  obtain ⟨b,c⟩ := mg_origin p s x
  have ru : Radial Q e u := xx.elim fun _ i => i.2.elim fun _ j => j.2.1
  exact mg_formula p xx a b c (p.unit_right ru) (p.unit_left (.inl rfl))

variable {n : X}

theorem mg_response (p : Spine Q e f o) (xx : Projective.pairing Q e x x n)
    (obs : mg_measure Q e f s x o q t) :
    ¬ Origin Q t ∧ ∃ b, Times Q e f s.val n b ∧ Times Q e f t b q := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,y⟩ := p.product (product_axes s.property).1 xx.1
  obtain ⟨u,eu⟩ := ops.sum_exists p.origin (Or.inl rfl) (product_axis y)
  have v : mg_affine Q e f s x x u := ⟨n,xx,b,y,eu⟩
  obtain ⟨_,tq,tu⟩ := (mg_radial p v).mp obs
  have rt := (product_axes tu).1
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr tu) p.unit).1
  obtain ⟨j,d⟩ := p.product rt (product_axis y)
  have eq := ops.cancel p.origin (p.left_dist eu (p.unit_right rt) d tu) tq
  exact ⟨live,b,y,eq ▸ d⟩

/-- Equal origin readings force equal squared norms on the same side. -/
theorem mg_recover (st : Start Q e f o)
    (l : Projective.pairing Q e x x n) (r : Projective.pairing Q e y y m)
    (a : mg_measure Q e f s x o q t) (b : mg_measure Q e f s y o q t) : n=m := by
  have p := st.1.spine
  obtain ⟨live,_,i,u⟩ := mg_response p l a
  obtain ⟨_,_,j,v⟩ := mg_response p r b
  obtain rfl := p.cancel_right live (cx_ab st u) (cx_ab st v)
  have ne := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr s.property) p.unit).1
  exact p.cancel_right ne (cx_ab st i) (cx_ab st j)

/-- Away from the origin, the same probe also distinguishes the two forms. -/
theorem mg_separate (st : Start Q e f o) {s' : mg_side Q e f}
    (l : Projective.pairing Q e x x n) (nz : ¬ Origin Q n)
    (a : mg_measure Q e f s x o q t) (b : mg_measure Q e f s' x o q t) : s=s' := by
  have p := st.1.spine
  obtain ⟨live,_,i,u⟩ := mg_response p l a
  obtain ⟨_,_,j,v⟩ := mg_response p l b
  obtain rfl := p.cancel_right live (cx_ab st u) (cx_ab st v)
  exact Subtype.ext (p.cancel_right nz i j)

#print axioms mg_valid
#print axioms mg_zero_value
#print axioms mg_origin
#print axioms mg_radial
#print axioms mg_response
#print axioms mg_recover
#print axioms mg_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
