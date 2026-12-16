import ReturnProjectivityBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}

/-- Fixing the test at e preserves the first coordinate. All quiet points
    have first coordinate zero, so every such point keeps its direction. -/
theorem pj_mirror_quiet (p : Spine Q e f o) (pair : pj_pair Q M N)
    (ee : N e e) (x : X) (quiet : sx_quiet Q e x) : pj_fixes Q M x := by
  obtain ⟨u,xu⟩ := pair.1.1 x
  obtain ⟨a,b,gx⟩ := p.cover x
  obtain ⟨_,c,gu⟩ := p.cover u
  obtain rfl := pair_unique p (pj_read p pair xu ee (dr_components p gx).1)
    (dr_components p gu).1
  have zero : Same Q e o a := fun t rt =>
    ⟨fun hit => (p.origin t hit).elim,fun hit => (quiet t rt ((gx.2.2.1 t rt).mp hit)).elim⟩
  obtain rfl := p.silent gx.1 zero
  refine ⟨u,xu,?_⟩
  rcases p.split gx.2.1 with hb|nb
  · obtain rfl := p.pin hb
    have hx : Origin Q x :=
      (p.axis (zero_axis p.origin) (p.labels gx (p.row_zero (zero_axis p.origin)))).symm ▸ p.origin
    exact ⟨u,.inr (fun ⟨t,q,_⟩ => hx t q),fun _ => Iff.rfl⟩
  obtain ⟨_,r,bc,_⟩ := p.divide_right gx.2.1 nb gu.2.1
  exact dr_align p gx gu (p.times_zero_right r) bc

/-- A witness whose second coordinate is one cannot keep its row under
    a motion reversing f. The f-reading would equal its own negative. -/
theorem pj_mirror_moves (p : Spine Q e f o) (pair : pj_pair Q M N)
    (fz : M f z) (turn : HalfTurn Q f z) (gb : Grid Q e f a e b) (bu : N b u) :
    ¬ SameRow Q b u := by
  intro row
  have bf := (dr_components p gb).2
  have uf : Projective.pairing Q e u f e :=
    ⟨bf.1,fun t v sc => (bf.2 t v sc).trans (row v)⟩
  obtain ⟨_,_,fb,_⟩ := pair_value p f b
  obtain ⟨_,_,fu,_⟩ := pair_value p f u
  obtain rfl := adjoint_unique p (pair_hermitian p bf fb) (adjoint_unit p)
  obtain rfl := adjoint_unique p (pair_hermitian p uf fu) (adjoint_unit p)
  exact p.unit (p.double_zero ⟨o,p.origin,turn_pair p turn fu (pj_read p pair fz bu fb)⟩)

/-- The same reflection acts in both slots. It fixes e, fixes the quiet
    direction, and sends a neighbour of e to a different direction. -/
theorem pj_mirror (p : Spine Q e f o) (anc : Anchor Q e) :
    ∃ M N, pj_pair Q M N ∧ pj_fixes Q M e ∧
      (∀ x, sx_quiet Q e x → pj_fixes Q M x) ∧
      ∃ b u, Q b e ∧ Q u e ∧ M b u ∧ ¬ Aligned Q b u := by
  obtain ⟨D,_,m,ee,fz,turn⟩ := silent_reversal_live p p.upright p.high
  have pair : pj_pair Q D D := ⟨⟨m.1,m.2.1⟩,⟨m.1,m.2.1⟩,m.2.2⟩
  refine ⟨D,D,pair,⟨e,ee,e,.inl rfl,fun _ => Iff.rfl⟩,pj_mirror_quiet p pair ee,?_⟩
  obtain ⟨_,a,_,ra,_,ae⟩ := anc
  obtain ⟨b,gb⟩ := p.incidence.make p.moves ra (.inl rfl)
  obtain ⟨u,bu⟩ := m.1 b
  have be := (gb.2.2.1 e (.inl rfl)).mp ae
  have k := (dr_components p gb).1
  have ue := (pair_hit p (pj_read p pair bu ee k)).mpr ((pair_hit p k).mp be)
  exact ⟨b,u,be,ue,bu,fun al => pj_mirror_moves p pair fz turn gb bu (ge_touch al be ue)⟩

#print axioms pj_mirror_quiet
#print axioms pj_mirror_moves
#print axioms pj_mirror
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
