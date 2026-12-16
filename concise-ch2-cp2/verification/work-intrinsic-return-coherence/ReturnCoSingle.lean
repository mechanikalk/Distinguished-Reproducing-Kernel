import ReturnCoRecover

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

/-- The one-target test after erasing the product observation. -/
def co_single (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J S k, sc_pair Q H J ∧ ge_walk Q e H S a ∧
    S a ∧ Q a k ∧ ∀ z, S z → Q z k → z=a

theorem co_erase (h : co_trials Q e o D) : co_single Q e o := by
  intro a ra
  rcases h _ ra with eq|⟨H,J,S,k,p,w,sa,ak,pin,_⟩
  · exact .inl eq
  exact .inr ⟨H,J,S,k,p,w,sa,ak,pin⟩

theorem co_all_products (st : Start Q e f o) (d : sc_pair Q D D)
    (m : sc_pair Q M N) : co_overlap Q D M := by
  have p := st.1.spine
  have ab : Abelian Q e f := by
    intro x y z xy
    exact (commute_abelian p).mp ((commute_presents p).mp (start_iff.mp st)).2 xy
  obtain ⟨_,_,_,_,_,xe⟩ := ((commute_presents p).mp (start_iff.mp st)).1
  have br : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩
  apply co_expand br m
  refine rs_weaken (ge_pair_cross (p.symmetric xe) ?_ d) m
  intro A B C T a b y z l r ea eb by' az
  have ay := sc_product p l ea ((p.aligned_axis _).mp (r.1.aligned eb)) by'
  have bz := sc_product p r eb ((p.aligned_axis _).mp (l.1.aligned ea)) az
  obtain rfl := p.incidence.rays.single (ab ay) bz
  exact fun _ => Iff.rfl

theorem co_single_roots (st : Start Q e f o) (h : co_single Q e o)
    (a : X) (ra : Radial Q e a) : ∃ t, Times Q e f t t a := by
  have p := st.1.spine
  rcases h _ ra with eq|⟨M,N,_,k,m,w,sa,ak,_⟩
  · subst a
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨_,r,ea⟩ := co_trace m w
  have g := (lm_start_back st).2.1
  have base := pj_start.mpr ⟨f,st⟩
  have ang := (pj_angle base.1 base.2).1
  obtain ⟨H,J,b,_,sq⟩ := er_square g (fun z => (ang z).mp) r sa (fun z => z k ak)
    ⟨a,ra,fun _ => Iff.rfl⟩ M N m
  obtain ⟨t,et,ta⟩ := (sq _ _).mp ea
  exact ⟨_,sc_product p b et ((p.aligned_axis _).mp (b.1.aligned et)) ta⟩

theorem co_of_roots (st : Start Q e f o)
    (roots : ∀ a, Radial Q e a → ∃ t, Times Q e f t t a) : lm_law Q e o := by
  have p := st.1.spine
  have round : rl_round Q e o := by
    obtain ⟨r,s,_⟩ := sx_dual st
    apply (bn_move_round s _ _).mpr
    apply (rl_history r).mpr
    apply (script_sign_history_iff r).mpr
    apply (script_sign_squares_iff r).mpr
    intro x rx
    obtain ⟨a,t⟩ := roots x ((s.radial _ _).mpr rx)
    exact ⟨a,(r.spine.incidence.projective_times r.spine.moves _ _ _).mp
      ((s.times _ _ _ _).mp ((p.incidence.projective_times p.moves _ _ _).mpr t))⟩
  obtain ⟨g,c⟩ := sc_recover.mpr ⟨f,st,round⟩
  exact lm_marked.mpr ⟨(ir_relax.mp g).2,c⟩

theorem co_single_iff (st : Start Q e f o) :
    co_single Q e o ↔ ∃ M, co_process Q e o M := by
  constructor
  · intro s
    obtain ⟨M,h⟩ := lm_growth.mp (co_of_roots st (co_single_roots st s))
    exact ⟨M,co_motion.mpr h⟩
  rintro ⟨_,h⟩
  exact co_erase (co_id h)

theorem co_single_iff_roots (st : Start Q e f o) :
    co_single Q e o ↔ ∀ a, Radial Q e a → ∃ t, Times Q e f t t a := by
  refine ⟨co_single_roots st,fun r => (co_single_iff st).mpr ?_⟩
  obtain ⟨M,h⟩ := lm_growth.mp (co_of_roots st r)
  exact ⟨M,co_motion.mpr h⟩

#print axioms co_single
#print axioms co_erase
#print axioms co_all_products
#print axioms co_single_roots
#print axioms co_of_roots
#print axioms co_single_iff
#print axioms co_single_iff_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
