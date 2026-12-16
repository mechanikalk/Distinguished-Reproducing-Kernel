import ReturnContactLabGeometry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.TransverseLab.Three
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


theorem outside : ¬ ∀ y : Pt F, Aligned Q pe y :=
  ge_off sym (pmv_live (pmv_turn_of swap_action (show act flip pf pe from rfl))
    (ex_live_e sym translated)) transverse

theorem upgrade {A B : Pt F → Pt F → Prop} (m : pmv_pair Q A B) :
    sc_pair Q A B := pmv_reflect sym (pmv_axis radial_trial) outside m

theorem axis : ∀ z, Radial Q pe z → z=(po : Pt F) ∨ ∃ P R, sc_pair Q P R ∧ P pe z := by
  intro z rz
  rcases pmv_axis radial_trial _ rz with eq|⟨P,R,m,h⟩
  · exact .inl eq
  exact .inr ⟨P,R,upgrade m,h⟩

theorem close_axis (x : Pt F) (al : Aligned Q pe x) : Radial Q pe x := by
  obtain ⟨z,rz,row⟩ := al
  exact row_eq row ▸ rz

theorem paired_scalar {A B : Pt F → Pt F → Prop} (m : pmv_pair Q A B) :
    ∃ a : F, a ≠ 𝟬 ∧ ∀ x y, A x y → y = sm a x := by
  have p := upgrade m
  have ne : (pe : Pt F) ≠ po := fun z => Skew.one_ne_zero (congrArg Prod.fst z)
  obtain ⟨u,eu⟩ := m.1.1 pe
  obtain ⟨a,ua⟩ := dep ne (close_axis _ (m.1.aligned eu))
  have na : a ≠ 𝟬 := by
    intro eq
    have uo : u = po := ua.trans (eq.symm ▸
      (show sm 𝟬 pe = (po : Pt F) from pair_eq (zero_mul _) (pair_eq (zero_mul _) (zero_mul _))))
    have zero : Origin Q (po : Pt F) := fun v edge => minus_live (edge.symm.trans (h_zero v))
    exact ex_live_e sym translated ((sc_origin p eu).mpr (uo.symm ▸ zero))
  refine ⟨a,na,?_⟩
  intro x y xy
  have eu' : act (sm a) pe u := ua.symm
  exact row_eq (ge_determined sym axis close_axis outside
    p (scalar_pair na) eu eu' (fun _ => Iff.rfl) xy (show act (sm a) x (sm a x) from rfl))

theorem hidden (e f : Pt F) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f) :
    ∃ z, sx_quiet Q e z ∧ sx_quiet Q f z ∧ ¬ Origin Q z := by
  have zero : Origin Q (po : Pt F) := fun v edge => minus_live (edge.symm.trans (h_zero v))
  obtain ⟨z,a,b,w,zw⟩ := third e f
  exact ⟨z,silent (fun eq => ne (eq.symm ▸ zero)) a,
    silent (fun eq => nf (eq.symm ▸ zero)) b,fun k => k _ zw⟩

theorem no_base {e o : Pt F} {M : Pt F → Pt F → Prop} : ¬ cpx_base Q e o M := by
  intro h
  obtain ⟨s,step,_,f,D,_,d,fe,seen,_⟩ := cpx_read h
  have ne := ex_live_e s step
  obtain ⟨z,a,b,z'⟩ := hidden e f ne (fun q => ne ((d.origin fe).mp q))
  exact z' (seen z a b)

#print axioms outside
#print axioms upgrade
#print axioms axis
#print axioms close_axis
#print axioms paired_scalar
#print axioms hidden
#print axioms no_base
end Concise.TransverseLab.Three

