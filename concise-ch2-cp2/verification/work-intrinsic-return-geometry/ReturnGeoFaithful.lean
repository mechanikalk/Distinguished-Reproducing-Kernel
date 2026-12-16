import ReturnGeoWalk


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

/-- A first component fixing the reference fixes every row. The
    second component, shifts and turns need no fixed-point tests. -/
theorem ge_fixed_base (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ x, Aligned Q e x → Radial Q e x) (outside : ¬ ∀ y, Aligned Q e y)
    (m : sc_pair Q M N)
    (eu : M e u) (er : SameRow Q e u) (xz : M x z) : SameRow Q x z := by
  rcases ge_spread sym m xz with row|sep
  · exact row
  have rx := sep e u eu er
  have no : ¬ ∃ P R, sc_pair Q P R ∧ P e x := by
    rintro ⟨P,R,p,ex⟩
    apply outside
    intro y
    obtain ⟨v,yv⟩ := m.1.1 y
    rcases ge_spread sym m yv with same|off
    · have yx : Aligned Q y x := ⟨_,sep _ _ yv same,fun _ => Iff.rfl⟩
      exact total_aligned_flip ((p.1.2.2 ex y).mpr yx)
    exact ⟨_,off _ _ eu er,fun _ => Iff.rfl⟩
  have xo := (axes _ rx).resolve_right no
  have rz := pin _ ((m.1.2.2 xz e).mp ⟨x,rx,fun _ => Iff.rfl⟩)
  have zo := (axes _ rz).resolve_right (by
    rintro ⟨_,_,p,ez⟩
    exact no ⟨_,_,sc_join p (rb_shift_back m),z,ez,xz⟩)
  have eq := xo.trans zo.symm
  cases eq
  exact fun _ => Iff.rfl

theorem ge_rows (p : sc_pair Q M N) (xa : M x a) (yb : M y b) :
    SameRow Q x y ↔ SameRow Q a b := by
  constructor
  · intro row t
    obtain ⟨w,wt⟩ := p.2.1.2.1 t
    exact (p.2.2 xa wt).symm.trans ((row _).trans (p.2.2 yb wt))
  intro row t
  obtain ⟨w,tw⟩ := p.2.1.1 t
  exact (p.2.2 xa tw).trans ((row _).trans (p.2.2 yb tw).symm)

/-- Agreement at one row determines the whole paired action. -/
theorem ge_determined {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (pin : ∀ x, Aligned Q e x → Radial Q e x) (outside : ¬ ∀ y, Aligned Q e y)
    (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z := by
  obtain ⟨u,ub⟩ := m.1.2.1 b
  obtain ⟨v,vz⟩ := m.1.2.1 z
  have r := ge_fixed_base sym axes pin outside (sc_join p (rb_shift_back m))
    ⟨b,eb,ub⟩ ((ge_rows m ea ub).mpr eq) (show Chain P (fun a c => M c a) x v from ⟨z,xz,vz⟩)
  exact (ge_rows m xy vz).mp r

/-- Agreement at one row determines the whole paired action. -/
theorem ge_faithful {P R : X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e) (neq : e≠o)
    (loc : ge_axis Q e o) (m : sc_pair Q M N) (p : sc_pair Q P R)
    (ea : M e a) (eb : P e b) (eq : SameRow Q a b)
    (xy : M x y) (xz : P x z) : SameRow Q y z := by
  obtain ⟨f,nf,q⟩ := ge_quiet live neq loc
  exact ge_determined sym (fun _ r => (ge_target live loc r).imp id And.left)
    (fun _ => ge_aligned live neq loc) (ge_off sym nf q) m p ea eb eq xy xz

#print axioms ge_fixed_base
#print axioms ge_rows
#print axioms ge_determined
#print axioms ge_faithful
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
