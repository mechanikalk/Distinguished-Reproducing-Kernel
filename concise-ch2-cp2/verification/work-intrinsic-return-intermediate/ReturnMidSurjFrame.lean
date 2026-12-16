import ReturnOrbitEntry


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
variable {x' y' z' w' u' v' : X}

theorem mi_surj_live (p : Spine Q e f o) (xx : Projective.pairing Q e x x e) :
    ¬ Origin Q x := by
  intro h
  obtain rfl := p.pin h
  exact p.unit ((pair_unique p xx (origin_pair p _)).symm ▸ p.origin)

/-- Two perpendicular live vectors determine the row of every point by
    the two scalar readings. No onto motion is used to obtain the frame. -/
theorem mi_surj_frame (p : Spine Q e f o) (nu : ¬ Origin Q u) (nv : ¬ Origin Q v)
    (uv : Projective.pairing Q e u v o)
    (xu : Projective.pairing Q e x u a) (xv : Projective.pairing Q e x v b)
    (yu : Projective.pairing Q e y u a) (yv : Projective.pairing Q e y v b) :
    SameRow Q x y := by
  obtain ⟨d,sum⟩ := nr_probe_chord p x y
  have ud := ro_sign_test_zero p sum ((probe_equal p xu yu).mpr rfl)
  have vd := ro_sign_test_zero p sum ((probe_equal p xv yv).mpr rfl)
  have do' := normal_span_of_live p nu nv
    (axes_probe p nu (origin_pair p _) (square_zero_flip p uv))
    (axes_probe p nu (origin_pair p _) (square_zero_flip p ud))
    (axes_probe p nv (origin_pair p _) (square_zero_flip p vd))
  subst d
  exact nr_probe_separate p sum (pair_origin p _) (pair_origin p _)

/-- A total correspondence preserving ordered probes already reaches
    every row. Read the target against the images of the two axes and
    use those values as the two coordinates of a preimage. -/
theorem mi_surj_ordered (p : Spine Q e f o) (anc : Anchor Q e)
    (tot : ∀ x, ∃ u, D x u)
    (keep : ∀ {x y u v}, D x u → D y v → SameProbes Q x y u v) (z : X) :
    ∃ x y, D x y ∧ SameRow Q y z := by
  obtain ⟨u,eu⟩ := tot e
  obtain ⟨v,fv⟩ := tot f
  have id : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl
    exact Iff.rfl⟩
  obtain ⟨ee,ff,ef⟩ := axes_norm p id rfl rfl anc
  have nu := mi_surj_live p ((probe_pair p (keep eu eu) _).mp ee)
  have nv := mi_surj_live p ((probe_pair p (keep fv fv) _).mp ff)
  have uv := (probe_pair p (keep eu fv) _).mp ef
  obtain ⟨a,ra,zu,_⟩ := pair_value p z u
  obtain ⟨b,rb,zv,_⟩ := pair_value p z v
  obtain ⟨x,g⟩ := p.incidence.make p.moves ra rb
  obtain ⟨xe,xf⟩ := SymmetryTest.frame_pairings p g
  obtain ⟨y,xy⟩ := tot x
  exact ⟨x,y,xy,mi_surj_frame p nu nv uv
    ((probe_pair p (keep xy eu) _).mp xe) ((probe_pair p (keep xy fv) _).mp xf) zu zv⟩

/-- Squaring removes all orientation ambiguity. An onto square on
    rows gives surjectivity on rows for the original relation. -/
theorem mi_surj_onto (du : Partners K L e f o) (m : ro_sign_motion K L D) (z : X) :
    ∃ x y, D x y ∧ SameRow (Links K) y z := by
  have tot (x : X) : ∃ y, Chain D D x y := by
    obtain ⟨w,xw⟩ := m.1 x
    obtain ⟨y,wy⟩ := m.1 w
    exact ⟨y,w,xw,wy⟩
  obtain ⟨p,anc,_⟩ := geometry (datum_returns_at du.1)
  obtain ⟨_,y,⟨w,_,wy⟩,row⟩ := mi_surj_ordered p anc tot (ro_sign_twice du m) z
  exact ⟨w,y,wy,row⟩

#print axioms mi_surj_live
#print axioms mi_surj_frame
#print axioms mi_surj_ordered
#print axioms mi_surj_onto
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
