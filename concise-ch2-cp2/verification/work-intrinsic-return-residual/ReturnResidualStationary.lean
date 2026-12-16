import ReturnResidualPath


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

/-- Pull back the contact of a proposed nonexceptional image. -/
theorem rs_image (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o) (off : sx_quiet Q e o)
    (d : Bridge Q Q D) (oy : D o y) (ey : Aligned Q e y) : y=o := by
  rcases ct_partner loc (ct_aligned neq loc ey) with eq|⟨_,_,p,py⟩
  · exact eq
  apply False.elim
  apply ge_contact_active sym sh
  intro b rb eb
  obtain ⟨t,rt,yt⟩ := (rb_contact_move sym p py).mp ⟨b,rb,eb⟩
  have yo : Radial Q e y := ct_aligned neq loc ey
  obtain ⟨M,N,m,et⟩ := (ct_partner loc rt).resolve_left fun eq =>
    off y yo (eq ▸ sym _ _ yt)
  have pair := sc_join (rb_shift_back p) m
  obtain ⟨x,xt⟩ := d.right t
  exact ge_contact_avoid sym sh off (ir_pair d.flip pair)
    (x:=x) ⟨y,t,oy,xt,e,py,et⟩ ((d.edge oy xt).mpr yt)

theorem rs_exception (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : ct_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o := by
  obtain ⟨y,_,d,oy,ey⟩ := turn o
  have eq := rs_image sym neq sh loc off d oy ey
  refine ⟨eq ▸ ct_aligned neq loc ey,?_⟩
  rintro ⟨_,_,p,eo⟩
  apply ge_contact_active sym sh
  intro t rt et
  obtain ⟨x,rx,ox⟩ := (rb_contact_move sym p eo).mp ⟨t,rt,et⟩
  exact off x rx ox


/-- If the reference is fixed under every paired motion, all
    bridges preserve the probes, without any crossing requirement. -/
theorem rs_stationary (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (ne : ¬ Origin Q e) (loc : ct_axis Q e o) (fixed : rb_still Q e)
    (d : Bridge Q Q D) : sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  have hit {a b} : ProbeHit Q M a b ↔ Q a b := by
    obtain ⟨c,ec⟩ := m.1.1 e
    obtain ⟨t,bt⟩ := m.1.1 b
    have row := ct_faithful sym ne neq loc (sc_refl Q) m rfl ec (fixed _ _ m _ ec) rfl bt
    exact (rb_hit sym m bt a).trans
      ⟨fun h => sym _ _ ((row a).mpr (sym _ _ h)),fun h => sym _ _ ((row a).mp (sym _ _ h))⟩
  exact hit.trans ((d.edge xu yv).trans hit.symm)

#print axioms rs_image
#print axioms rs_exception
#print axioms rs_stationary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
