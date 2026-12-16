import ReturnExcNeighbors
import ReturnExcCoverage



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


/-- A common neighbor of the reference and its quiet image cannot
    turn to either of the two marks. -/
theorem ex_excess (sym : ∀ x y, Q x y → Q y x)
    (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (axis : ∀ x, Radial Q e x → x=e ∨ x=o)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (ee : Q e e) (ff : Q f f) (q : sx_quiet Q e f)
    (few : ex_few Q (Q e)) (second : Q o o → ex_few Q (Q o)) : False := by
  have no : ¬ Q f e := q e (.inl rfl)
  have apart : ¬ Radial Q e f := by
    intro h
    rcases axis _ h with eq|eq
    · exact no (eq.symm ▸ ee)
    exact q o (.inr miss) (eq ▸ ff)
  apply apart
  right
  rintro ⟨t,et,ft⟩
  obtain ⟨D,y,d,ty,p⟩ := spin t
  have nt : ¬ Q t t := by
    intro tt
    have small : ex_few Q (Q y) := by
      rcases p with eq|eq
      · exact eq.symm ▸ few
      subst y
      exact second ((d.edge ty ty).mp tt)
    obtain ⟨b,eb⟩ := d.left e
    obtain ⟨c,fc⟩ := d.left f
    rcases small b c y ((d.edge ty eb).mp (sym _ _ et))
      ((d.edge ty fc).mp (sym _ _ ft)) ((d.edge ty ty).mp tt) with r|r|r
    · exact no ((rr_row_copy d.flip eb fc r e).mp ee)
    · exact no (sym _ _ ((rr_row_copy d.flip eb ty r f).mpr (sym _ _ ft)))
    exact no ((rr_row_copy d.flip fc ty r e).mpr (sym _ _ et))
  have yo := p.resolve_left fun eq => nt ((d.edge ty ty).mpr (eq.symm ▸ ee))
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
    rcases few e t z ee et ez with r|r|r
    · exact no (sym _ _ ((r f).mpr (sym _ _ ft)))
    · exact dis ⟨e,sym _ _ ((r u).mpr (sym _ _ uz)),sym _ _ et⟩
    exact dis ⟨u,uu,(r u).mpr (sym _ _ uz)⟩
  rcases axis u ru with eq|eq
  · subst u
    exact dis ⟨e,ee,sym _ _ et⟩
  exact nt ((d.edge ty ty).mpr (eq ▸ uu))

theorem ex_not_still (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : ¬ rb_still Q e := by
  intro fixed
  obtain ⟨_,miss,_⟩ := ex_exception sym step ret loc turn
  have ne := ex_live_e sym step
  have axis : ∀ x, Radial Q e x → x=e ∨ x=o := by
    intro x r
    rcases loc _ r with eq|⟨_,_,p,ex⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have no : ¬ Q o e := fun oe =>
    ((ex_contact sym step ret).2 o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  have spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) := by
    intro x
    obtain ⟨y,D,d,xy,a⟩ := turn x
    obtain ⟨z,r,row⟩ := a
    obtain ⟨T,g,l⟩ := ex_bridge sym d
    exact ⟨T,z,g,l x y z xy (fun i => (row i).symm),axis _ r⟩
  obtain ⟨D,f,d,ef,q⟩ := ex_quiet_image spin axis miss ret
  obtain ⟨few,second⟩ := ex_neighbors sym step axis ret d ef q ee miss
  exact ex_excess sym spin axis miss ee ((d.edge ef ef).mp ee) q few second

#print axioms ex_excess
#print axioms ex_not_still
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
