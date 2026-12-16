import ReturnPureBack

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

variable {A B : X → X → X → X → Prop} {r q : X}

/-- The relation commutes, on incidence rows, with every label motion
    preserving the actual pairing. It need not be a motion itself. -/
def mg_central (Q : X → X → Prop) (e : X) (M : X → X → Prop) :=
  ∀ D, Transport (Projective.pairing Q e) D →
    ∀ {x u v a b}, M x u → D x v → D u a → M v b → SameRow Q a b

/-- Require homogeneity only for the images of the marked point
    and its scalar multiples. No coordinate decomposition is assumed. -/
def mg_central_line (Q : X → X → Prop) (e : X) (M : X → X → Prop) :=
  ∀ {a x y}, M e a → Radial Q e x → M x y → ProjectiveScale Q e x a y

def mg_central_involutive (Q M : X → X → Prop) :=
  ∀ {x y z}, M x y → M y z → SameRow Q z x

/-- A pairing isometry carrying any requested point onto the chosen
    line. The original bridge need not preserve the scalar pairing. -/
theorem mg_central_move (s : Start Q e f o) (x : X) :
    ∃ D y, Transport (Projective.pairing Q e) D ∧ D x y ∧ Radial Q e y := by
  have p := s.1.spine
  obtain ⟨_,t,d,xt,rt⟩ := p.orbits.transitive x
  obtain ⟨u,eu⟩ := d.right e
  obtain ⟨v,fv⟩ := d.right f
  obtain ⟨a,ra,xu,_⟩ := pair_value p x u
  have xv := silent_pair p (silent_bridge d.flip xt fv
    (fun k r hit => p.origin _ (((p.low t).mp rt k r).mpr hit)))
  obtain ⟨uu,vv,uv⟩ := axes_norm p d.flip eu fv s.from_contact
  exact ⟨_,a,pure_change s uu vv uv,⟨a,o,xu,xv,p.row_zero ra⟩,ra⟩

/-- The actual transverse reflection forces the image of each
    point on the fixed line to lie on that same line. -/
theorem mg_central_axis (p : Spine Q e f o) (c : mg_central Q e M)
    (r : Radial Q e x) (m : M x y) : Radial Q e y := by
  obtain ⟨D,d,fix,line⟩ := axis_reflection p
  obtain ⟨u,yu⟩ := d.1 y
  exact line y u yu (c D ((probe_symmetry_iff p).mp d) m (fix x r) yu m)

/-- Commutation relates every value to one value on the marked line. -/
theorem mg_central_scale (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (l : mg_central_line Q e M) (ea : M e a)
    (m : M x y) : ProjectiveScale Q e a x y := by
  have p := s.1.spine
  have ra := mg_central_axis p c (.inl rfl) ea
  obtain ⟨D,t,d,xt,rt⟩ := mg_central_move s x
  obtain ⟨u,yu⟩ := d.1 y
  obtain ⟨b,tb⟩ := all t
  have sc := ev_scaled_axis p (cx_ab s (scaled_value p ra (l ea rt tb)))
  have row := c D d m xt yu tb
  exact ev_pull_scale p (ev_inverse_pull ((probe_symmetry_iff p).mpr d)) xt yu
    (pj_row sc (fun k => (row k).symm))

theorem mg_central_line_of_pull (p : Spine Q e f o) (m : ev_pull Q M) :
    mg_central_line Q e M :=
  fun a r b => ev_pull_scale p m a b (ev_scaled_axis p (p.unit_right r))

/-- Every total relation acting by a scalar has a probe pullback.
    In particular its outputs are unique up to row equivalence. -/
theorem mg_central_pull (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (ra : Radial Q e a) (sc : ∀ {x y}, M x y → ProjectiveScale Q e a x y) :
    ev_pull Q M := by
  have p := s.1.spine
  refine ⟨all,?_⟩
  intro k
  obtain ⟨_,adj⟩ := adjoint_exists p ra
  obtain ⟨j,sj⟩ := scale_full p adj.1 k
  refine ⟨j,?_⟩
  intro x y xy
  obtain ⟨_,r,h,_⟩ := pair_value p x k
  obtain ⟨_,i⟩ := p.product ra r
  exact (probe_equal p (ev_scale_right p sj (adj.reverse p) h (cx_ab s i))
    (scale_pairing_left p (sc xy) h i)).mpr rfl

theorem mg_central_of_scale (p : Spine Q e f o)
    (sc : ∀ {x y}, M x y → ProjectiveScale Q e a x y) : mg_central Q e M := by
  intro D d x u v i j xu xv ui vj
  have m := (probe_symmetry_iff p).mpr d
  have pull : ev_pull Q D := by
    refine ⟨m.1,?_⟩
    intro k
    obtain ⟨l,h⟩ := m.2.1 k
    exact ⟨l,fun r => m.2.2 r h⟩
  exact pj_same p (ev_pull_scale p pull xv ui (sc xu)) (sc vj)

#print axioms mg_central
#print axioms mg_central_line
#print axioms mg_central_involutive
#print axioms mg_central_move
#print axioms mg_central_axis
#print axioms mg_central_scale
#print axioms mg_central_line_of_pull
#print axioms mg_central_pull
#print axioms mg_central_of_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
