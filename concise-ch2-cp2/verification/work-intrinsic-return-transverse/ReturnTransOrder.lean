import ReturnTransPlane
import ReturnTransChart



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


theorem tr_weaken (g : tr_chart Q e o M) : tr_plane Q e o M := by
  obtain ⟨f,st⟩ := tr_start g
  have p := (sx_table st).spine
  obtain ⟨sym,thin,zero,step,turn,r,_⟩ := g
  refine ⟨sym,thin,⟨zero_axis zero,Polar.clean p (dual_tests_start.mpr st).1.geometry.anchor e,
    tr_calibrate zero step⟩,step,turn,r,?_⟩
  intro a ra
  rcases rl_one_hit (sx_of_start st).2 ra with eq|⟨⟨A,B,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨A,B,sc_basic m,ea⟩,pin⟩

theorem tr_cross_of (st : Start Q e f o) (ae : Q a e)
    (m : sc_pair Q M N) : ge_cross Q e M N := by
  have p := (sx_table st).spine
  have center := (central_iff p).mpr ((commute_abelian p).mp st.2.1)
  apply ge_pair_cross (p.symmetric ae) _ m
  intro A B C D a b y z h g ea eb by' az
  have eq := center _ _ (sc_parallel p h) (sc_parallel p g) (sc_fixed p h) (sc_fixed p g)
    a b y z ea eb by' az
  subst z
  exact fun _ => Iff.rfl

/-- The paths representing the two products end on the same line.
    A single crossed contact for this pair makes their rows equal. -/
theorem tr_order (g : tr_plane Q e o M) (p : Spine Q e f o)
    (cross : ∀ D T, sc_pair Q D T → ge_cross Q e D T) : Abelian Q e f := by
  have axis := g.2.2.2.2.2.2
  intro a b z ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases axis a ra with eq|⟨⟨A,B,h,ea⟩,_⟩
  · subst a
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  rcases axis b rb with eq|⟨⟨C,D,j,eb⟩,_⟩
  · subst b
    obtain rfl := p.incidence.rays.single ab (p.times_zero_right ra)
    exact p.times_zero_left ra
  obtain ⟨i,w,v,l,k,ei,ew,wv,il,lk,vk⟩ := cross A B h C D j
  have eq : w=b := p.axis rb (fun t => (sc_row j eb ew t).symm)
  subst w
  obtain ⟨u,au⟩ := j.1.1 a
  have uk := (j.2.2 au lk).mp ((h.2.2 ea il).mp ei)
  have same := ge_touch (ge_same_direction (sc_join j h) (sc_join h j)
    (show Chain C A e v from ⟨b,eb,wv⟩) (show Chain A C e u from ⟨a,ea,au⟩)) vk uk
  have ru := p.parallel_axis (sc_parallel p j) (sc_fixed p j) ra au
  have vu := p.axis ru same
  have zv := p.incidence.rays.single ab (sc_product p h ea rb wv)
  exact (zv.trans vu).symm ▸ sc_product p j eb ra au

/-- The crossed comparison is equivalent, over the weaker plane,
    to the condition that a scalar can be read in every paired frame. -/
theorem tr_order_iff : tr_chart Q e o M ↔
    tr_plane Q e o M ∧ ∀ D T, sc_pair Q D T → ge_cross Q e D T := by
  constructor
  · intro g
    obtain ⟨f,st⟩ := tr_start g
    obtain ⟨a,_,ae⟩ := tr_calibrate g.2.2.1 g.2.2.2.1
    exact ⟨tr_weaken g,fun _ _ => tr_cross_of st ae⟩
  rintro ⟨g,cross⟩
  obtain ⟨f,p,a⟩ := tr_spine g
  have st := start_iff.mpr ((commute_presents p).mpr
    ⟨a,(commute_abelian p).mpr (tr_order g p cross)⟩)
  exact ⟨g.1,g.2.1,tr_zero g,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,sc_first_of st⟩

#print axioms tr_weaken
#print axioms tr_cross_of
#print axioms tr_order
#print axioms tr_order_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
