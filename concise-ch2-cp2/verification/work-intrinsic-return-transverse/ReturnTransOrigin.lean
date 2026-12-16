import ReturnTransBase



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


/-- A local calibration, without a silent point. The candidate origin
    is on the reference axis. One predecessor contacts the reference,
    while the reference does not contact itself. -/
def tr_mark (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  Radial Q e o ∧ ¬ Q e e ∧ ∃ a, M a o ∧ Q a e

theorem tr_active (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (mark : tr_mark Q e o M) :
    ¬ Origin Q e ∧ e≠o ∧ sx_quiet Q e o ∧ ¬ sx_quiet Q e e := by
  obtain ⟨_,_,a,ao,ae⟩ := mark
  obtain ⟨m,oe,⟨f,u,v,q,_,_,_⟩,alt⟩ := step
  have ne : ¬ Origin Q e := fun h => h _ (sym _ _ ae)
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨t,r,ft⟩ => q t r ft
  have fo := (m.compare ne bf ao).mp (rb_shift_meet sym be ae)
  have off : sx_quiet Q e o := fun t rt h => q t rt ((fo t rt).mpr h)
  have self : ¬ sx_quiet Q e e := by
    intro silent
    have same : Same Q e o e := fun t rt =>
      ⟨fun h => (off t rt h).elim,fun h => (silent t rt h).elim⟩
    exact off e (.inl rfl) (((m.compare ne ao oe).mpr same e (.inl rfl)).mp ae)
  exact ⟨ne,fun eq => self (fun t r h => off t r (eq ▸ h)),off,self⟩

/-- The exception is silent as soon as all other radial targets
    are reached by paired motions. No turn or full reply is used. -/
theorem tr_origin (sym : ∀ x y, Q x y → Q y x) (step : tr_step Q e o M)
    (mark : tr_mark Q e o M)
    (reach : ∀ b, Radial Q e b → b=o ∨ ∃ P R, sc_pair Q P R ∧ P e b) : Origin Q o := by
  obtain ⟨_,_,off,self⟩ := tr_active sym step mark
  have excludes {b : X} (q : sx_quiet Q e b) : ¬ ∃ P R, sc_pair Q P R ∧ P e b := by
    rintro ⟨_,_,p,eb⟩
    apply self
    intro t rt et
    obtain ⟨w,rw,bw⟩ := (rb_contact_move (e:=e) sym p eb).mp ⟨t,rt,et⟩
    exact q w rw bw
  have fixed : rb_still Q o := by
    intro P R p z oz
    obtain ⟨b,rb,row⟩ := (p.1.2.2 oz e).mp ⟨o,mark.1,fun _ => Iff.rfl⟩
    have qb : sx_quiet Q e b := by
      intro t rt bt
      obtain ⟨w,rw,ow⟩ := (rb_contact_move (e:=e) sym p oz).mpr ⟨t,rt,(row t).mp bt⟩
      exact off w rw ow
    exact (reach b rb).resolve_right (excludes qb) ▸ row
  have moving : ¬ rb_still Q e := by
    intro stop
    apply self
    intro b rb eb
    obtain ⟨P,R,p,ex⟩ := (reach b rb).resolve_left
      (fun eq => off e (.inl rfl) (eq ▸ sym _ _ eb))
    exact mark.2.1 ((stop _ _ p _ ex e).mpr (sym _ _ eb))
  intro t ot
  apply off t _ ot
  right
  rintro ⟨w,ew,tw⟩
  exact moving (rb_still_next sym (rb_still_next sym (rb_still_next sym fixed ot) tw)
    (sym _ _ ew))

#print axioms tr_mark
#print axioms tr_active
#print axioms tr_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
