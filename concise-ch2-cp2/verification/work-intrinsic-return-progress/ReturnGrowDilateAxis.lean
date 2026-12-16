import ReturnExcModels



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

variable {U V : X → X → Prop}

/-- Moving the mark along its ray leaves the set of radial names intact. -/
theorem gr_dilate_ray (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a) (b : X) :
    Radial Q a b ↔ Radial Q e b := by
  have rb : Aligned Q a b ↔ Aligned Q e b :=
    ⟨fun h => total_aligned_flip ((d.1.2.2 ea b).mpr (total_aligned_flip h)),
     fun h => total_aligned_flip ((d.1.2.2 ea b).mp (total_aligned_flip h))⟩
  have live := ex_live_e h.1 (ex_shift_of h.2.1)
  have ne := (ex_projections h).2.2.2.1
  refine ⟨fun r => ge_aligned live ne h.2.2.1 (rb.mp ⟨_,r,fun _ => Iff.rfl⟩),?_⟩
  intro r
  obtain ⟨t,rt,row⟩ := rb.mpr ⟨_,r,fun _ => Iff.rfl⟩
  exact ((ir_iff.mp (ex_reconstruct h)).1 r row) ▸ rt

/-- Paired walks survive a nonzero change of scale. The repeated
    motion for the preimage of a target reads that target at the new mark. -/
theorem gr_dilate_walk (h : ex_joint Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (rb : Radial Q a b) :
    b=o ∨ ∃ H J S, sc_pair Q H J ∧ ge_walk Q a H S b ∧ S b ∧ ∀ x, S x → Radial Q b x := by
  obtain ⟨g,c⟩ := ex_reconstruct h
  obtain ⟨zero,clas,_,ne,_⟩ := ex_projections h
  have live := ex_live_e h.1 (ex_shift_of h.2.1)
  have ray := gr_dilate_ray h d ea
  have r := (ray b).mp rb
  obtain ⟨x,xb⟩ := d.1.2.1 b
  have rx := ge_aligned live ne h.2.2.1 ((d.1.2.2 xb e).mpr ⟨_,r,fun _ => Iff.rfl⟩)
  rcases (ir_shorten g c).2 x rx with eq|⟨H,J,m,read⟩
  · subst x
    exact .inl ((clas b).1.mp ((sc_origin d xb).mp zero))
  obtain ⟨t,at'⟩ := m.1.1 a
  obtain ⟨v,tv⟩ := m.1.1 t
  have xv := (read U V d v).mpr ⟨a,t,v,ea,at',tv,fun _ => Iff.rfl⟩
  have vb := (ir_distinct g (ir_shorten g c).2) r (sc_row d xv xb)
  subst v
  refine .inr ⟨H,J,sx_next Q (sx_quiet Q a),m,
    fun _ start step => step _ _ _ (start _ at') tv,?_,?_⟩
  · obtain ⟨u,nu,q,k⟩ := (ir_angular g c b).mpr ⟨_,r,fun _ => Iff.rfl⟩
    exact ⟨u,nu,fun i h => q i ((ray i).mp h),k⟩
  rintro y ⟨u,nu,q,k⟩
  exact (fc_axis_of g c).2 y ⟨u,nu,fun i h => q i ((ray i).mpr h),k⟩ b r

#print axioms gr_dilate_ray
#print axioms gr_dilate_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
