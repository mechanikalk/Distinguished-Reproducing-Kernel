import ReturnGeoContactTwo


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
/-- The two-row bound is incompatible with turning the common
    neighbor of e and f back to the axis. It would have either
    three different neighbors or a disjoint loop. -/
theorem ge_contact_moving (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : ¬ rb_still Q e := by
  intro fixed
  apply neq
  apply rb_still_only sym _ sh loc fixed
  intro ee
  have ne := rb_shift_live sym sh
  have ro := (ge_contact_exception sym neq sh loc turn off).1
  have miss := ro.resolve_left neq
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases rb_shift_partner ne loc r with eq|⟨_,_,p,ex⟩
    · exact .inr eq
    exact .inl (r.resolve_right fun dis => dis ⟨e,ee,(fixed _ _ p _ ex e).mp ee⟩).symm
  obtain ⟨f,t,_,fe,te,tf,bound⟩ := ge_contact_two sym neq sh loc turn off fixed ee
  obtain ⟨y,D,b,ty,ey⟩ := turn t
  have d : Bridge Q Q D := ⟨b.1,b.2.1,b.2.2.1⟩
  rcases axis y (rb_shift_aligned ne neq loc ey) with eq|eq
  · subst y
    obtain ⟨i,ei⟩ := d.left e
    obtain ⟨j,fj⟩ := d.left f
    rcases bound i ((d.edge ei ty).mp (sym _ _ te)) with ti|eq
    · rcases bound j ((d.edge fj ty).mp (sym _ _ tf)) with tj|eq
      · have ij : SameRow Q i j := fun u => (ti u).symm.trans (tj u)
        exact fe ((rr_row_copy d.flip ei fj ij e).mp ee)
      subst j
      exact fe ((d.flip.same_row ty fj e).mp te)
    subst i
    exact fe (sym _ _ ((d.flip.same_row ty ei f).mp tf))
  subst y
  obtain ⟨u,ue⟩ := d.right e
  have uu := (d.edge ue ue).mpr ee
  have dis : ¬ ∃ z, Q u z ∧ Q t z := by
    rintro ⟨z,uz,tz⟩
    obtain ⟨w,zw⟩ := d.left z
    exact miss ⟨w,(d.edge ue zw).mp uz,(d.edge ty zw).mp tz⟩
  have ru : Radial Q e u := by
    right
    rintro ⟨z,ez,uz⟩
    rcases bound z (sym _ _ ez) with row|eq
    · exact dis ⟨u,uu,(row u).mpr (sym _ _ uz)⟩
    subst z
    exact dis ⟨e,uz,te⟩
  rcases axis u ru with eq|eq
  · subst u
    exact dis ⟨e,ee,te⟩
  exact off o ro (eq ▸ uu)

/-- The isolated row requires only silence of o, with no disjunction
    about contacts at other names and no addresses for turns. -/
theorem ge_contact_origin (sym : ∀ x y, Q x y → Q y x) (neq : e≠o)
    (sh : rb_shift Q e o) (loc : rb_local Q e o)
    (turn : ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y)
    (off : sx_quiet Q e o) : Origin Q o := by
  have move := ge_contact_moving sym neq sh loc turn off
  obtain ⟨ro,lost⟩ := ge_contact_exception sym neq sh loc turn off
  have fixed := rb_still_mark (rb_shift_live sym sh) neq loc ro lost
  intro t ot
  apply off t _ ot
  right
  rintro ⟨x,ex,tx⟩
  exact move (rb_still_next sym (rb_still_next sym (rb_still_next sym fixed ot) tx)
    (sym _ _ ex))

#print axioms ge_contact_moving
#print axioms ge_contact_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
