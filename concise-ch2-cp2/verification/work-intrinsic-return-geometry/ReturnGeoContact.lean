import ReturnRigidEntry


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
/-- One quiet point suffices to place the exceptional name in the
    quiet class. No turn or chosen preimage is used. -/
theorem ge_contact_off (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (test : ∀ x, (∃ a, Radial Q e a ∧ Q x a) ∨ Same Q e x o) :
    sx_quiet Q e o := by
  obtain ⟨f,_,q⟩ := rb_shift_quiet (rb_shift_live sym sh) neq loc
  have same := (test f).resolve_left fun ⟨a,r,hit⟩ => q a r hit
  exact fun a r hit => q a r ((same a r).mpr hit)

theorem ge_contact_active (sym : ∀ x y, Q x y → Q y x)
    (sh : rb_shift Q e o) : ¬ sx_quiet Q e e := by
  intro q
  obtain ⟨M,a,m,ao,ae,oe,one⟩ := sh
  have step {x y} (xy : M x y) := rb_shift_row sym m (one e q) xy
  exact q e (.inl rfl) ((step oe).mp ((step ao).mp ae))

/-- No point reached from o by a paired action can be incident with o.
    The shift would transport this edge to the reference. -/
theorem ge_contact_avoid (sym : ∀ x y, Q x y → Q y x)
    (sh : rb_shift Q e o) (off : sx_quiet Q e o)
    (p : sc_pair Q M N) (ox : M o x) : ¬ Q o x := by
  intro tx
  have q : sx_quiet Q e x := by
    intro t rt xt
    obtain ⟨a,ra,oa⟩ := (rb_contact_move sym p ox).mpr ⟨t,rt,xt⟩
    exact off a ra oa
  obtain ⟨_,_,m,_,_,oe,one⟩ := sh
  exact q e (.inl rfl) (sym _ _ ((rb_shift_row sym m (one x q) oe).mp tx))

/-- A turn of o to the axis must land at o. Otherwise an axial
    contact can be transported there. The square for the motion
    from that point to its contact pulls a forbidden edge back to o. -/
theorem ge_contact_image (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o) (off : sx_quiet Q e o)
    (d : rb_turn Q D) (oy : D o y) (ey : Aligned Q e y) : y=o := by
  have ne := rb_shift_live sym sh
  rcases rb_shift_partner ne loc (rb_shift_aligned ne neq loc ey) with eq|⟨_,_,p,py⟩
  · exact eq
  apply False.elim
  apply ge_contact_active sym sh
  intro b rb eb
  obtain ⟨t,rt,yt⟩ := (rb_contact_move sym p py).mp ⟨b,rb,eb⟩
  have yo : Radial Q e y := rb_shift_aligned ne neq loc ey
  obtain ⟨M,N,m,et⟩ := (rb_shift_partner ne loc rt).resolve_left fun eq =>
    off y yo (eq ▸ sym _ _ yt)
  have pair := sc_join (rb_shift_back p) m
  obtain ⟨x,z,ox,yz,xz⟩ := d.2.2.2 _ _ pair o y oy
  have row := sc_row pair yz (show _ from ⟨e,py,et⟩)
  exact ge_contact_avoid sym sh off pair ox
    ((d.2.2.1 oy xz).mpr (sym _ _ ((row y).mpr (sym _ _ yt))))

theorem ge_contact_exception (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Radial Q e o ∧ ¬ ∃ M N, sc_pair Q M N ∧ M e o := by
  obtain ⟨y,_,d,oy,ey⟩ := turn o
  have eq := ge_contact_image sym neq sh loc off d oy ey
  refine ⟨eq ▸ rb_shift_aligned (rb_shift_live sym sh) neq loc ey,?_⟩
  rintro ⟨_,_,p,eo⟩
  apply ge_contact_active sym sh
  intro t rt et
  obtain ⟨x,rx,ox⟩ := (rb_contact_move sym p eo).mp ⟨t,rt,et⟩
  exact off x rx ox

#print axioms ge_contact_off
#print axioms ge_contact_active
#print axioms ge_contact_avoid
#print axioms ge_contact_image
#print axioms ge_contact_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
