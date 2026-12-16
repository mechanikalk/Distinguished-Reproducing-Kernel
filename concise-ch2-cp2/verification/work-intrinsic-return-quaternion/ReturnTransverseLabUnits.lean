import ReturnTransverseLabObstruction

/-! A fixed quarter-turn and a single noncommuting unit refute a cyclic reading. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Joint Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {F : Type} [Skew F]

theorem unit_action {a : F} (ha : a*a⁎=𝟭) :
    sc_pair Q (act (sm a)) (act (sm a)) := by
  have na : a ≠ 𝟬 := by
    intro z
    rw [z,zero_mul] at ha
    exact Skew.one_ne_zero ha.symm
  have iv : Skew.inv a = a⁎ := mul_cancel na ((mulI na).trans ha.symm)
  have out := scalar_pair na
  rw [iv,cjJ] at out
  exact out

/-- The two orders yield b a b* and a on the first coordinate.
A shared positive column would force the coordinates to agree. -/
theorem unit_order {a b : F} (ha : a*a⁎=𝟭) (hb : b*b⁎=𝟭)
    (ab : a*b ≠ b*a) :
    let P := act (sm a)
    let A := act (sm b)
    let T := fun x y => ∃ z, A z x ∧ P z y
    ¬ ∃ u v t, Chain T A pe u ∧ Chain A T pe v ∧ Q u t ∧ Q v t := by
  intro P A T
  have p := unit_action ha
  have m := unit_action hb
  have h : sc_pair Q T T := sc_join (rb_shift_back m) p
  have first := sc_join h m
  have second := sc_join m h
  have undo : A (sm b⁎ pe) pe := by
    change sm b (sm b⁎ pe)=pe
    rw [sm_mul,hb,sm_one]
  have left : Chain T A pe (sm b (sm a (sm b⁎ pe))) :=
    ⟨_,⟨sm b⁎ pe,undo,rfl⟩,rfl⟩
  have right : Chain A T pe (sm a pe) := ⟨_,rfl,pe,rfl,rfl⟩
  rintro ⟨u,v,t,eu,ev,ut,vt⟩
  have uv := (second.1.2.2 ev u).mp (total_aligned_flip (first.1.aligned eu))
  have eq := (row_eq (sc_row first left eu)).trans
    ((row_eq (ge_touch uv ut vt)).trans (row_eq (sc_row second ev right)))
  rw [sm_mul,sm_mul] at eq
  have k : b*a*b⁎*𝟭=a*𝟭 := congrArg Prod.fst eq
  rw [mul1,mul1] at k
  have back : b⁎*b=𝟭 := (Skew.normal b).symm.trans hb
  apply ab
  calc
    a*b = (b*a*b⁎)*b := congrArg (fun c => c*b) k.symm
    _ = b*a := by rw [mulA (b*a),back,mul1]

/-- One legal distinguishing motion and one legal trial action suffice
to exhibit an actual failure of the requested positive comparison. -/
theorem unit_failure {a b : F} (ha : a*a⁎=𝟭) (hb : b*b⁎=𝟭)
    (aa : a*a= -𝟭) (sign : (𝟭 : F) ≠ -𝟭) (ab : a*b ≠ b*a) :
    let P := act (sm a)
    let i := sm a pe
    let j := sm a⁎ pe
    let A := act (sm b)
    let T := fun x y => ∃ z, A z x ∧ P z y
    pmv_pair Q P P ∧ P pe i ∧ P j pe ∧ Q i j ∧ ¬ Q j j ∧
    pmv_pair Q A A ∧
    ¬ ∃ u v t, Chain T A pe u ∧ Chain A T pe v ∧ Q u t ∧ Q v t := by
  intro P i j A T
  refine ⟨pmv_of (unit_action ha),rfl,?_,?_,?_,
    pmv_of (unit_action hb),unit_order ha hb ab⟩
  · change sm a (sm a⁎ pe)=pe
    rw [sm_mul,ha,sm_one]
  · change h (sm a pe) (sm a⁎ pe) = -𝟭
    rw [h_left,h_right,show h (pe : Pt F) pe = 𝟭 from h_e _,cjJ,one_mul,aa]
  intro hit
  change h (sm a⁎ pe) (sm a⁎ pe) = -𝟭 at hit
  have back : a⁎*a=𝟭 := (Skew.normal a).symm.trans ha
  rw [h_left,h_right,show h (pe : Pt F) pe = 𝟭 from h_e _,cjJ,one_mul,back] at hit
  exact sign hit

#print axioms unit_action
#print axioms unit_order
#print axioms unit_failure
end Concise.TransverseLab
