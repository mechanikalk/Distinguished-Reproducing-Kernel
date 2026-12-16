import ReturnResidualSolution
import ReturnResidualModels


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

/-- A pair fixes directions, so the first arrow out of the
    reference preserves every quiet comparison there. -/
theorem fc_quiet (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (ea : M e a) (fe : sx_quiet Q f e) : sx_quiet Q f a := by
  intro t rt hit
  obtain ⟨u,ut⟩ := m.2.1.2.1 t
  obtain ⟨v,rv,row⟩ := (m.2.1.2.2 ut f).mpr ⟨t,rt,fun _ => Iff.rfl⟩
  exact fe v rv (sym _ _ ((row e).mpr (sym _ _ ((m.2.2 ea ut).mpr hit))))

/-- No iteration or simultaneous schedule is used in this test. -/
def fc_axis (Q : X → X → Prop) (e : X) :=
  sx_next Q (sx_quiet Q e) e ∧
    ∀ x, sx_next Q (sx_quiet Q e) x → ∀ a, Radial Q e a → Radial Q a x

theorem fc_names (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (ax : fc_axis Q e) (cover : ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a) :
    ct_axis Q e o := by
  refine ⟨⟨_,fun _ base step => step _ base,ax.1,
    fun x h => ⟨x,ax.2 x h e (.inl rfl),fun _ => Iff.rfl⟩⟩,?_⟩
  intro a ra
  rcases cover a ra with eq|⟨M,N,m,ea⟩
  · exact .inl eq
  refine .inr ⟨⟨M,N,m,ea⟩,?_⟩
  intro b row
  obtain ⟨f,nf,ef,fe⟩ := ax.1
  have fb : sx_quiet Q f b := fun t rt k =>
    fc_quiet sym m ea fe t rt ((row t).mpr k)
  rcases ax.2 b ⟨f,nf,ef,fb⟩ a ra with eq|miss
  · exact eq.symm
  exact (ne ((sc_origin m ea).mpr (fun t k => miss ⟨t,k,(row t).mp k⟩))).elim

theorem fc_axis_of (g : ir_base Q e o) (c : sc_cycle Q e o) : fc_axis Q e := by
  have ne := sc_live g.1 g.2.2.1
  have pin : DistinctAxis Q e := ir_distinct g (ir_shorten g c).2
  refine ⟨(ir_angular g c e).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩,?_⟩
  intro x sx a ra
  rcases rb_shift_partner ne (rb_local_of g c) ra with rfl|⟨M,N,m,ea⟩
  · exact .inr fun ⟨t,ot,_⟩ => g.2.1 _ ot
  have xa := (m.1.2.2 ea x).mp (total_aligned_flip ((ir_angular g c x).mp sx))
  obtain ⟨t,rt,row⟩ := total_aligned_flip xa
  rcases rt with rfl|miss
  · exact .inl (pin ra (fun z => (row z).symm)).symm
  exact .inr fun ⟨w,aw,xw⟩ => miss ⟨w,aw,(row w).mpr xw⟩

#print axioms fc_quiet
#print axioms fc_axis
#print axioms fc_names
#print axioms fc_axis_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
