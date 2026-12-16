import ReturnMeetMoveFew
import ReturnMeetTransport
import ReturnMeetPositive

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

/-- Even the selected transverse trial already rules out a regular
paired image of the reference at every radial target. -/
theorem mt_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have self : sx_quiet Q e e :=
    fun t rt et => mt_positive sym step free turns axes ⟨t,rt,et⟩
  obtain ⟨_,_,_,_,_,test⟩ := turns.2
  obtain ⟨S,k,l,_,ek,pin⟩ := co_ref test (mt_ne step free)
  have all := l (fun A => ∀ z, sx_quiet Q e z → A z) (fun _ h => h)
    (fun _ h z ez => ⟨e,ex_live_e sym step,h e self,ez⟩)
  have unique : ∀ z, sx_quiet Q e z → Q z k → z=e :=
    fun z ez => pin z (all z ez)
  obtain ⟨y,ky⟩ := step.1.total k
  exact mt_preserved_false sym step turns.1 axes self ek unique ky
    (mt_transport sym axes turns.1 step self ek unique ky)

theorem mt_exception (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  have no := mt_no_cover sym step free turns
  have lost : ¬ ∃ P R, sc_pair Q P R ∧ P e o :=
    fun p => no fun _ r => (loc _ r).elim (fun eq => eq.symm ▸ p) id
  have neq : e≠o := fun eq => lost ⟨_,_,sc_refl Q,eq⟩
  have miss : ¬ ∃ z, Q e z ∧ Q o z := by
    intro t
    apply no
    intro a ra
    exact (loc _ ra).resolve_left fun eq =>
      (ra.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ t)
  refine ⟨neq,miss,lost,?_⟩
  intro P R p z oz
  obtain ⟨a,ra,row⟩ := (p.1.2.2 oz e).mp ⟨o,.inr miss,fun _ => Iff.rfl⟩
  rcases loc a ra with eq|⟨_,_,m,ea⟩
  · exact eq ▸ row
  obtain ⟨_,n,go⟩ := ge_saturate m
  exact (lost ⟨_,_,sc_join n (rb_shift_back p),z,go _ _ _ ea row,oz⟩).elim

theorem mt_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turns : co_turns Q e o)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  obtain ⟨f,_,q,d,fe,_⟩ := turns.2
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

#print axioms mt_no_cover
#print axioms mt_exception
#print axioms mt_moving
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
