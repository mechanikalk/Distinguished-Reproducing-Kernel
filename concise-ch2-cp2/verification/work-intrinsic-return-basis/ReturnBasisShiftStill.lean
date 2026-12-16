import ReturnBasisShiftAxis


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

/-- A point whose row is stationary under every half of a paired motion. -/
def rb_still (Q : X → X → Prop) (x : X) :=
  ∀ M N, sc_pair Q M N → ∀ z, M x z → SameRow Q x z

theorem rb_shift_back (p : sc_pair Q M N) :
    sc_pair Q (fun x z => M z x) (fun x z => N z x) :=
  ⟨⟨p.1.2.1,p.1.1,fun h k => (p.1.2.2 h k).symm⟩,
    ⟨p.2.1.2.1,p.2.1.1,fun h k => (p.2.1.2.2 h k).symm⟩,
    fun h k => (p.2.2 h k).symm⟩

theorem rb_still_mark (ne : ¬ Origin Q e) (notEq : e≠o) (loc : rb_local Q e o)
    (ro : Radial Q e o) (lost : ¬ ∃ M N, sc_pair Q M N ∧ M e o) : rb_still Q o := by
  intro M N m z oz
  have rz := rb_shift_aligned ne notEq loc ((m.1.2.2 oz e).mp ⟨o,ro,fun _ => Iff.rfl⟩)
  rcases rb_shift_partner ne loc rz with rfl|⟨_,_,p,ez⟩
  · exact fun _ => Iff.rfl
  exact (lost ⟨_,_,sc_join p (rb_shift_back m),z,ez,oz⟩).elim

/-- A moving neighbor would share a contact with its image, although
    that image is aligned with it. Only the same row is possible. -/
theorem rb_still_next (sym : ∀ x y, Q x y → Q y x) (fixed : rb_still Q x)
    (xy : Q x y) : rb_still Q y := by
  intro M N m z yz
  obtain ⟨v,xv⟩ := m.2.1.1 x
  have xz := (fixed _ _ (sc_swap sym m) _ xv z).mpr (sym _ _ ((m.2.2 yz xv).mp (sym _ _ xy)))
  obtain ⟨t,r,row⟩ := (m.1.2.2 yz y).mp ⟨_,.inl rfl,fun _ => Iff.rfl⟩
  obtain rfl := r.resolve_right (fun miss => miss ⟨x,sym _ _ xy,(row x).mpr (sym _ _ xz)⟩)
  exact row

theorem rb_still_only (sym : ∀ x y, Q x y → Q y x) (no : ¬ Q e e)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (fixed : rb_still Q x) : x=o := by
  have ne := rb_shift_live sym sh
  obtain ⟨_,oe,active⟩ := rb_shift_off sym no sh
  have xray : Radial Q e x := by
    right
    rintro ⟨y,ey,xy⟩
    have stop := rb_still_next sym (rb_still_next sym fixed xy) (sym _ _ ey)
    apply active
    intro t rt et
    obtain ⟨_,_,m,mt⟩ := (rb_shift_partner ne loc rt).resolve_left
      (fun eq => oe (eq ▸ sym _ _ et))
    exact no ((stop _ _ m _ mt e).mpr (sym _ _ et))
  rcases rb_shift_partner ne loc xray with eq|⟨_,_,m,ex⟩
  · exact eq
  have row := fixed _ _ (rb_shift_back m) e ex
  obtain rfl := xray.resolve_right (fun miss => ne fun t et => miss ⟨t,et,(row _).mpr et⟩)
  exfalso
  apply active
  intro t rt et
  obtain ⟨_,_,p,mt⟩ := (rb_shift_partner ne loc rt).resolve_left
    (fun eq => oe (eq ▸ sym _ _ et))
  exact no ((fixed _ _ p _ mt e).mpr (sym _ _ et))

#print axioms rb_still
#print axioms rb_shift_back
#print axioms rb_still_mark
#print axioms rb_still_next
#print axioms rb_still_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
