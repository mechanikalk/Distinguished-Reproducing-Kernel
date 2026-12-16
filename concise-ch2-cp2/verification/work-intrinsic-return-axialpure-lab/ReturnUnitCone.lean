import ReturnUnitGeometry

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

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

/-- Each diagonal slot is a norm. Its kernel consists of the origin. -/
theorem mg_cone_slot (p : Spine Q e f o) (h : hg_slot Q e f a a x) :
    SquareValue Q e f x ∧ (Origin Q x ↔ Origin Q a) := by
  obtain ⟨b,ab,m⟩ := h
  refine ⟨⟨a,b,ab,m⟩,?_,?_⟩
  · intro z
    rcases p.split ab.radial with za|na
    · exact za
    exact (p.product_nonzero na (ab.live p na) m z).elim
  intro za
  obtain rfl := p.pin za
  exact p.incidence.rays.single (p.times_zero_left ab.1) m ▸ p.origin

theorem mg_cone_sum (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (add : Plus Q e f x y z) :
    Origin Q z ↔ Origin Q x ∧ Origin Q y := by
  have h := (p.incidence.projective_plus p.moves _ _ _).mpr add
  constructor
  · intro nz
    constructor
    · exact (p.split h.1).resolve_right (fun nx => norm_sum_live p sx sy nx add nz)
    exact (p.split h.2.1).resolve_right (fun ny =>
      norm_sum_live p sy sx ny ((Seed.moves p.incidence p.moves).commute p.origin add) nz)
  rintro ⟨zx,zy⟩
  exact (norm_equal p add).mpr zy ▸ zx

/-- The tail of either form has a nonnegative norm and vanishes
    precisely when both tail coordinates vanish. -/
theorem mg_cone_tail (st : Start Q e f o) (b₁ : hg_slot Q e f a a x)
    (b₂ : hg_slot Q e f b b y) (add : Plus Q e f x y z) :
    SquareValue Q e f z ∧ (Origin Q z ↔ Origin Q a ∧ Origin Q b) := by
  have p := st.1.spine
  obtain ⟨sx,l⟩ := mg_cone_slot p b₁
  obtain ⟨sy,r⟩ := mg_cone_slot p b₂
  exact ⟨square_sum p st.from_contact sx sy add,
    (mg_cone_sum p sx sy add).trans (and_congr l r)⟩

theorem mg_cone_triple (p : Spine Q e f o) :
    (Origin Q A.1 ∧ Origin Q A.2.1 ∧ Origin Q A.2.2) ↔ A=(o,o,o) := by
  constructor
  · rintro ⟨a,b,c⟩
    exact Prod.ext (p.pin a) (Prod.ext (p.pin b) (p.pin c))
  rintro rfl
  exact ⟨p.origin,p.origin,p.origin⟩

/-- The compact form is anisotropic on the full homogeneous space,
    including the chart at infinity. -/
theorem mg_cone_compact (st : Start Q e f o) (side : s.val=e)
    (aa : mg_form Q e f s A A u) :
    SquareValue Q e f u ∧ (u=o ↔ A=(o,o,o)) := by
  have p := st.1.spine
  obtain ⟨x,y,z,w,first,l,r,tail,sign⟩ := aa
  obtain ⟨sx,zero⟩ := mg_cone_slot p first
  obtain ⟨sw,both⟩ := mg_cone_tail st l r tail
  have add := (mg_pos p side).mp sign
  have eq : u=o ↔ Origin Q u := ⟨fun h => h.symm ▸ p.origin,fun h => p.pin h⟩
  exact ⟨square_sum p st.from_contact sx sw add,eq.trans
    ((mg_cone_sum p sx sw add).trans ((and_congr zero both).trans (mg_cone_triple p)))⟩

#print axioms mg_cone_slot
#print axioms mg_cone_sum
#print axioms mg_cone_tail
#print axioms mg_cone_triple
#print axioms mg_cone_compact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
