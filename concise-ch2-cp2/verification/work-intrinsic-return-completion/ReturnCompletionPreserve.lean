import ReturnCompletionDecided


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The test on the generated line uses the same presentations as
    the existing classification. The next results remove dependence
    on the particular presentation. -/
def lub_test (K : X → X → X → Prop) (e : X) :=
  ∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y),
    cx_frame K e R E F O ∧ lub_decided R E F O

theorem lub_preserve (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (m : cx_fixed Q e f R E F T) (c : lub_decided Q e f o) :
    lub_decided R E F O := by
  intro V sub decide pop bd
  let P := fun x => ∃ y, T x y ∧ V y
  have inside : ∀ x, P x → cb_constructible Q e f o x := by
    rintro _ ⟨_,w,v⟩
    exact cb_transport k t s (cx_reverse m) w (sub _ v)
  have test : ∀ x, cb_constructible Q e f o x → P x ∨ ¬ P x := by
    intro x cx
    obtain ⟨y,xy⟩ := m.2.1 x (cb_real s cx)
    rcases decide y (cb_transport h s t m xy cx) with v|n
    · exact .inl ⟨y,xy,v⟩
    apply Or.inr
    rintro ⟨z,xz,v⟩
    exact n (cx_fixed_single s.1.spine t.1.spine m xz xy ▸ v)
  have back {a b} (ab : T a b) (u : lub_upper R E F V b) : lub_upper Q e f P a := by
    refine ⟨(m.1 ab).1,?_⟩
    rintro _ ⟨y,xy,v⟩
    exact (cb_order_iff h k s t m xy ab).mpr (u.2 y v)
  obtain ⟨y,v⟩ := pop
  obtain ⟨x,xy⟩ := m.2.2.1 y (cb_real t (sub y v))
  obtain ⟨b,u⟩ := bd
  obtain ⟨a,ab⟩ := m.2.2.1 b u.1
  obtain ⟨l,up,least⟩ := c P inside test ⟨x,y,xy,v⟩ ⟨a,back ab u⟩
  obtain ⟨r,lr⟩ := m.2.1 l up.1
  refine ⟨r,⟨(m.1 lr).2,?_⟩,?_⟩
  · intro w vw
    obtain ⟨z,zw⟩ := m.2.2.1 w (cb_real t (sub w vw))
    exact cb_order h s m zw lr (up.2 z ⟨w,zw,vw⟩)
  intro d top
  obtain ⟨i,id⟩ := m.2.2.1 d top.1
  exact cb_order h s m lr id (least i (back id top))

theorem lub_test_frame (u : cx_frame K e R E F O) :
    lub_test K e ↔ lub_decided R E F O := by
  refine ⟨?_,fun c => ⟨Y,R,E,F,O,u,c⟩⟩
  rintro ⟨_,_,_,_,_,v,c⟩
  obtain ⟨_,m⟩ := (cx_frames v u).mp ⟨Eq,bridge_identity _⟩
  exact lub_preserve v.1 v.2.1 u.1 u.2.1 m c

#print axioms lub_test
#print axioms lub_preserve
#print axioms lub_test_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
