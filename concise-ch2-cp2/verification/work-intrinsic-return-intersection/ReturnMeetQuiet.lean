import ReturnMeetBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- With a common axis orbit, two incident directions that are quiet on
their own axes cannot have disjoint sets of quiet points. -/
theorem mt_share (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (step : ex_shift Q e o M) (self : sx_quiet Q e e) (ek : Q e k)
    (dis : ∀ x, sx_quiet Q e x → sx_quiet Q k x → False) : False := by
  refine mt_intersect sym step self (ex_live (ex_live_e sym step) axes turn k)
    ?_ ?_ (sym _ _ ek) (ex_self sym axes turn self k) dis
  · intro t kt et
    have h := ex_transitive sym axes turn
      (show Aligned Q e t from ⟨t,et,fun _ => Iff.rfl⟩)
      (total_aligned_flip (show Aligned Q k t from ⟨t,kt,fun _ => Iff.rfl⟩))
    exact ex_along sym axes turn h self e (.inl rfl) (sym _ _ ek)
  intro t kt w kw
  exact ex_transitive sym axes turn (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩)
    ⟨w,kw,fun _ => Iff.rfl⟩

/-- Transfer an isolated incidence in the quiet set of the reference
to every direction. The output is determined up to alignment. -/
theorem mt_partner (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ek : Q e k) (pin : ∀ z, sx_quiet Q e z → Q z k → z=e) (x : X) :
    ∃ b, Q x b ∧ ∀ z, sx_quiet Q x z → Q z b → Aligned Q x z := by
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
  obtain ⟨j,kj⟩ := p.2.1.1 k
  obtain ⟨b,bj⟩ := d.right j
  refine ⟨b,(d.edge xa bj).mpr ((p.2.2 v kj).mp ek),?_⟩
  intro z xz zb
  obtain ⟨c,zc⟩ := d.left z
  obtain ⟨u,uc⟩ := p.1.2.1 c
  have ca := ex_reverse sym axes turn (rr_quiet d xa zc xz)
  have ec := ex_reverse sym axes turn (ex_along sym axes turn (total_aligned_flip ea) ca)
  have eu : sx_quiet Q e u := by
    intro t rt ut
    obtain ⟨l,rl,cl⟩ := (rb_contact_move (e:=e) sym p uc).mp ⟨t,rt,ut⟩
    exact ec _ rl cl
  have eq := pin u eu ((p.2.2 uc kj).mpr ((d.edge zc bj).mp zb))
  subst u
  exact four_aligned d.flip xa zc (ex_transitive sym axes turn (total_aligned_flip ea) (p.1.aligned uc))

/-- Extend the column test to its direction by changing both legs of
a paired motion. -/
theorem mt_pin_axis (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (pin : ∀ z, sx_quiet Q x z → Q z b → Aligned Q x z)
    (xz : sx_quiet Q x z) (bt : Radial Q b t) (zt : Q z t) : Aligned Q x z := by
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn
    (show Aligned Q b t from ⟨t,bt,fun _ => Iff.rfl⟩)
  obtain ⟨u,uz⟩ := p.2.1.2.1 z
  have xu := ex_along sym axes turn (total_aligned_flip (p.2.1.aligned uz)) xz
  have al := pin u xu (((sc_swap sym p).2.2 uz v).mpr zt)
  exact ex_transitive sym axes turn al (p.2.1.aligned uz)

#print axioms mt_share
#print axioms mt_partner
#print axioms mt_pin_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
