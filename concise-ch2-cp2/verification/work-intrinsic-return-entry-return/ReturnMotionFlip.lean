import ReturnMotionBinary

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

/-- If every direction is binary, the shift produces a conjugate
which fixes the first column and changes the second. -/
theorem pmr_independent (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f)
    (bin : ∀ z, pmr_binary Q z)
    (turn : ∀ z, ∃ T, Bridge Q Q T ∧ T z e)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) :
    ¬¬ ∃ V, Generation.Parallel Q V ∧ ∀ a b, V a b →
      (Q a e ↔ Q b e) ∧ (Q a f → ¬ Q b f) := by
  intro bad
  have change {a b} (ab : M a b) (eq : SameRow Q a b) : False := by
    have rule := (pmx_contact sym step q).2 _ _ ab
    have avoid : ¬ Q a e := fun h => rule.mp h _ (.inl rfl) ((eq _).mp h)
    exact avoid (rule.mpr (fun t rt bt => avoid
      (sym _ _ (((bin e).1 _ rt a).mpr (sym _ _ ((eq t).mpr bt))))))
  have quiet {x k} (r : ¬ Q x k) : sx_quiet Q k x := fun t rt xt =>
    r (sym _ _ (((bin k).1 t rt x).mpr (sym _ _ xt)))
  obtain ⟨y,ey⟩ := step.1.1 e
  have hits : ¬¬ ∃ a, Q e a ∧ Q y a := fun no =>
    change ey ((bin e).1 y (.inr no))
  apply hits
  rintro ⟨a,ea,ya⟩
  obtain ⟨T,t,ae⟩ := turn a
  let V := ir_push T M
  have p := pmr_parallel sym bin (pmx_push t step.1)
  obtain ⟨u,eu⟩ := t.left e
  obtain ⟨v,yv⟩ := t.left y
  have uv : V u v := ⟨e,y,eu,yv,ey⟩
  have keep := fun {i j} (ij : V i j) => pmr_carry sym (bin e) p uv
    ⟨fun _ => (t.edge yv ae).mp ya,fun _ => (t.edge eu ae).mp ea⟩ ij
  apply bad
  refine ⟨V,p,fun i j ij => ⟨keep ij,?_⟩⟩
  intro it jt
  obtain ⟨w,zw⟩ := p.total z
  have kf := pmr_carry sym (bin f) p ij ⟨fun _ => jt,fun _ => it⟩ zw
  have eq := joint z w ez fz (quiet fun h => ez _ (.inl rfl) ((keep zw).mpr h))
    (quiet fun h => fz _ (.inl rfl) (kf.mpr h))
  obtain ⟨l,r,lz,rw,lr⟩ := zw
  exact change lr ((ir_push_row t lz rw).mpr eq)

theorem pmr_binary_project (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (bin : ∀ z, pmr_binary Q z)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y)
    (p : Generation.Parallel Q V) (keep : ∀ a b, V a b →
      (Q a e ↔ Q b e) ∧ (Q a f → ¬ Q b f))
    (xe : Q x e) (ye : Q y e) (same : Same Q f x y) : SameRow Q x y := by
  have m := pmr_parallel sym bin step.1
  obtain ⟨u,xu⟩ := m.total x
  obtain ⟨v,yv⟩ := m.total y
  have contact := (pmx_contact sym step q).2
  have eu := (contact _ _ xu).mp xe
  have ev := (contact _ _ yv).mp ye
  apply dc_parallel_row sym (parallel_reverse m) xu yv
  have off {x k} (r : ¬ Q x k) : sx_quiet Q k x := fun t rt xt =>
    r (sym _ _ (((bin k).1 t rt x).mpr (sym _ _ xt)))
  have nf := fun h : Origin Q f => (bin f).2.1.elim fun a ⟨_,af,_⟩ => h a (sym _ _ af)
  have hit := (m.compare nf xu yv).mp same f (.inl rfl)
  rcases (bin f).2.2 u with fu|fu
  · obtain ⟨a,ua⟩ := p.total u
    obtain ⟨b,vb⟩ := p.total v
    apply dc_parallel_row sym (parallel_reverse p) ua vb
    exact joint a b (off fun h => eu _ (.inl rfl) ((keep u a ua).1.mpr h))
      (off ((keep u a ua).2 fu)) (off fun h => ev _ (.inl rfl) ((keep v b vb).1.mpr h))
      (off ((keep v b vb).2 (hit.mp fu)))
  exact joint u v eu (off fu) ev (off fun h => fu (hit.mpr h))

#print axioms pmr_independent
#print axioms pmr_binary_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
