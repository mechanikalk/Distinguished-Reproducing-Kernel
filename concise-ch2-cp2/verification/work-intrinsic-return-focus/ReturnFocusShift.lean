import ReturnFocusSlide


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

open NativeIncidencePlane (AddPoint)

/-- The shift is a point comparison. The two witnesses are the other
    grid direction and the predecessor of the origin. All quantifiers
    in AddPoint, Same, Radial, Origin and sx_quiet also range over X. -/
def fc_shift (Q : X → X → Prop) (e o : X) :=
  ∃ f a,
    (∀ x, ∃ y, AddPoint Q e f e x y) ∧
    (∀ y, ∃ x, AddPoint Q e f e x y) ∧
    (∀ {k x y u v}, ¬ Origin Q k → AddPoint Q e f e x u → AddPoint Q e f e y v →
      (Same Q k x y ↔ Same Q k u v)) ∧
    AddPoint Q e f e a o ∧ Q a e ∧ AddPoint Q e f e o e ∧
    (∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, AddPoint Q e f e u v ∧ Q u t ∧ Q v t) ∧
    ∀ x y, AddPoint Q e f e x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

theorem fc_shift_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_shift Q e o := by
  obtain ⟨Y,R,G,E,F,O,d,_,de,do',st,_⟩ := ir_solve g c
  obtain ⟨f,df⟩ := d.right F
  have p := (start_iff.mp st).realizes.spine
  have m := fc_parallel d de df p
  obtain ⟨_,A,zero,_,neg,ae⟩ := ((commute_presents p).mp (start_iff.mp st)).1
  obtain rfl := p.pin zero
  obtain ⟨a,da⟩ := d.right A
  have ao := (fc_slide d de df p da do').mpr (PolarSpectral.polar_spectral_swap p neg)
  have unit := (sum_laws p).reversible.zero p.origin
  refine ⟨f,a,m.total,m.onto,m.compare,ao,(d.edge da de).mpr ae,
    (fc_slide d de df p do' de).mpr (unit E).2,?_,?_⟩
  · rintro t quiet ⟨x,xt⟩
    obtain ⟨T,dt⟩ := d.left t
    obtain ⟨U,dx⟩ := d.left x
    have ut := (d.edge dx dt).mp xt
    have nt : ¬ Origin R T := fun z => z _ (p.symmetric ut)
    obtain ⟨_,_,_,_,oe,_,keep⟩ := sx_step_of st
    have off := keep T (ir_quiet d de dt quiet) nt _ _ oe
    obtain ⟨V,uv⟩ := (sc_translate p E).total U
    obtain ⟨y,dy⟩ := d.right V
    have same := ((sc_translate p U).compare nt (unit U).2
      (PolarSpectral.polar_spectral_swap p uv)).mp off
    exact ⟨x,y,(fc_slide d de df p dx dy).mpr uv,xt,
      (d.edge dy dt).mpr ((same T (.inl rfl)).mp ut)⟩
  intro x y xy
  rcases ge_contact_test g y with hit|same
  · exact .inr hit
  have ne := sc_live g.1 g.2.2.1
  exact .inl (((m.compare ne xy ao).mpr same e (.inl rfl)).mpr ((d.edge da de).mpr ae))

theorem fc_shift_read (h : fc_shift Q e o) : ge_shift Q e o := by
  obtain ⟨f,a,total,onto,compare,ao,ae,oe,off,test⟩ := h
  exact ⟨AddPoint Q e f e,a,⟨total,onto,compare⟩,ao,ae,oe,off,test⟩

#print axioms fc_shift
#print axioms fc_shift_of
#print axioms fc_shift_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
