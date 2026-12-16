import ReturnArithmeticCentral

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- Displace at the new mark by entering through the inverse partner
    and leaving through the forward motion. -/
def un_shift (H J M : X → X → Prop) (x y : X) :=
  ∃ a b, J a x ∧ M a b ∧ H b y

theorem un_parallel (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J) :
    pmx_map Q H := by
  refine ⟨p.1.1,p.1.2.1,?_⟩
  intro k x y u v _ xu yv s t rt
  obtain ⟨a,ta⟩ := p.2.1.2.1 t
  have ra := (p.2.1.2.2 ta k).mpr (rw_align rt)
  exact (p.2.2 xu ta).symm.trans
    (((rw_same sym).mpr s a (rw_line.mpr ra)).trans (p.2.2 yv ta))

theorem un_shift_map (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (m : pmx_map Q M) : pmx_map Q (un_shift H J M) := by
  have enter := un_parallel sym (rb_shift_back (sc_swap sym p))
  have leave := un_parallel sym p
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := p.2.1.2.1 x
    obtain ⟨b,ab⟩ := m.1 a
    obtain ⟨y,by'⟩ := p.1.1 b
    exact ⟨y,a,b,ax,ab,by'⟩
  · intro y
    obtain ⟨b,by'⟩ := p.1.2.1 y
    obtain ⟨a,ab⟩ := m.2.1 b
    obtain ⟨x,ax⟩ := p.2.1.1 a
    exact ⟨x,a,b,ax,ab,by'⟩
  rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,d,cy,cd,dv⟩ s
  exact leave.2.2 nk bu dv (m.2.2 nk ab cd (enter.2.2 nk ax cy s))

theorem un_along (m : LineMotion Q H) (ei : H e i) (r : Aligned Q e a) :
    Aligned Q i a :=
  total_aligned_flip ((m.2.2 ei a).mp (total_aligned_flip r))

theorem un_hit (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (bu : H b u) (r : Radial Q e t) (bt : Q b t) :
    ∃ v, Radial Q i v ∧ Q u v := by
  obtain ⟨v,tv⟩ := p.2.1.1 t
  have ev := (p.2.1.2.2 tv e).mp (rw_align r)
  exact rw_hit sym (rw_line.mpr (un_along p.1 ei ev)) ((p.2.2 bu tv).mp bt)

theorem un_shift_step (sym : ∀ x y, Q x y → Q y x) (p : sc_pair Q H J)
    (ei : H e i) (fj : H f j) (s : rw_step Q e f M) : rw_step Q i j (un_shift H J M) := by
  rintro x u ⟨a,b,ax,ab,bu⟩
  rcases s _ _ ab with ⟨t,r,bt⟩|⟨ae,w⟩
  · exact .inl (un_hit sym p ei bu r bt)
  refine .inr ⟨(sc_swap sym p).2.2 ax ei |>.mp ae,?_⟩
  rcases w with ea|⟨t,d,V,r,bt,g,ad,ed⟩
  · exact .inl (un_along p.1 ei ((p.2.1.2.2 ax e).mp ea))
  obtain ⟨v,rv,uv⟩ := un_hit sym p fj bu r bt
  obtain ⟨c,xc⟩ := g.left x
  have dc : ir_push V J d c := ⟨a,x,ad,xc,ax⟩
  have ec := ((ir_pair g (sc_swap sym p)).1.2.2 dc e).mp ed
  exact .inr ⟨v,c,V,rv,uv,g,xc,un_along p.1 ei ec⟩

#print axioms un_shift
#print axioms un_parallel
#print axioms un_shift_map
#print axioms un_along
#print axioms un_hit
#print axioms un_shift_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
