import ReturnContactQuiet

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

/-- Either self-reading of e rules out full radial coverage. -/
theorem cpx_partial (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (proj : ∀ x y, Q x e → Q y e → Same Q f x y → SameRow Q x y) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have ne := ex_live_e sym step
  have nf : ¬ Origin Q f := fun h => ne ((d.origin fe).mp h)
  have back := lc_reverse sym axes (lc_weak sym axes loc) q
  apply cpx_fixed sym step loc q nf proj axes
  intro fixed
  have line (z : X) (rz : Radial Q e z) : z=e := by
    obtain ⟨_,_,p,ez⟩ := axes _ rz
    exact (rz.resolve_right (fun h => ne fun t et =>
      h ⟨t,et,(fixed _ _ p _ ez t).mp et⟩)).symm
  have row (z : X) (al : Aligned Q e z) : SameRow Q e z := by
    obtain ⟨b,rb,r⟩ := al
    exact line _ rb ▸ r
  have ee : Q e e := by
    rcases mt_decide sym step q e with ⟨t,r,et⟩|silent
    · exact line _ r ▸ et
    have ff := rr_quiet d.flip fe fe silent
    have ef := cpx_quiet sym step q nf proj silent back q ff
    have lift {i} (ie : Q i e) : Q i f := sym _ _ ((ef i).mp (sym _ _ ie))
    obtain ⟨p,pe⟩ := (ex_contact_of sym step q).1
    have rp : Radial Q e p := by
      right
      rintro ⟨z,ez,pz⟩
      have ze := sym _ _ ez
      have prows := proj p z pe ze (rb_shift_meet sym (lift pe) (lift ze))
      have pp := (prows p).mpr (sym _ _ pz)
      obtain ⟨a,T,v,pa,ea⟩ := loc p pe
      have r := row _ ea
      exact silent _ (.inl rfl) ((r e).mpr (sym _ _ ((r a).mpr ((v.edge pa pa).mp pp))))
    exact (silent _ (.inl rfl) (line _ rp ▸ pe)).elim
  have ff := (d.edge fe fe).mpr ee
  have apart : ¬ Q e f := back f (.inl rfl)
  apply (show ¬¬ ∃ x, Q x e ∧ Q x f from by
    intro bad
    have h : Radial Q e f := .inr (fun ⟨z,ez,fz⟩ => bad ⟨z,sym _ _ ez,sym _ _ fz⟩)
    exact apart ((line f h).symm ▸ ee))
  rintro ⟨x,xe,hit⟩
  have decide (z : X) : Q z f ∨ sx_quiet Q f z := by
    obtain ⟨a,za⟩ := d.left z
    rcases mt_decide sym step q a with ⟨t,r,at'⟩|silent
    · exact .inl ((d.edge za fe).mpr (line _ r ▸ at'))
    exact .inr (rr_quiet d.flip fe za silent)
  obtain ⟨a,T,v,xa,ea⟩ := loc x xe
  obtain ⟨b,eb⟩ := v.left e
  obtain ⟨c,fc⟩ := v.left f
  have r := row _ ea
  have be := sym _ _ ((r b).mpr ((v.edge xa eb).mp xe))
  have ce := sym _ _ ((r c).mpr ((v.edge xa fc).mp hit))
  have split {i} (ie : Q i e) : SameRow Q e i ∨ Q i f := by
    rcases decide i with h|h
    · exact .inr h
    exact .inl (proj _ _ ee ie (fun t rt =>
      ⟨fun u => (back _ rt u).elim,fun u => (h _ rt u).elim⟩))
  have bc : ¬ Q b c := fun h => apart ((v.edge eb fc).mpr h)
  have bf := (split be).resolve_left (fun p => bc ((p c).mp (sym _ _ ce)))
  have cf := (split ce).resolve_left (fun p => bc (sym _ _ ((p b).mp (sym _ _ be))))
  have sameBC := proj b c be ce (rb_shift_meet sym bf cf)
  exact bc ((sameBC c).mpr ((v.edge fc fc).mp ff))

#print axioms cpx_partial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
