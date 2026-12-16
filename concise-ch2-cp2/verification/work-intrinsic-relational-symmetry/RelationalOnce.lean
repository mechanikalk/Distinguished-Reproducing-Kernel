import RelationalCriterion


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

local notation "L" => Links K

/-- A single paired motion takes the first mark to any required
    radial point. Its image there is determined up to every copy of
    the same row, including any names for that row. -/
def rl_once (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ M N, rl_pair Q M N ∧
    ∀ b, (∃ t, M e t ∧ SameRow Q t b) ↔ b=a

theorem rl_once_of (r : ReturnsAt K e f o) : rl_once L e o := by
  intro a ra
  have al : Aligned L e a := ⟨a,ra,fun _ => Iff.rfl⟩
  rcases r.1.2.2.1.1 a al with eq|⟨M,N,m,ea⟩
  · exact .inl eq
  refine .inr ⟨M,N,rl_old r m,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨t,et,row⟩
    apply r.1.2.2.1.regular r.active r.spine.origin al
    intro z
    obtain ⟨u,uz⟩ := m.2.1.2.1 z
    exact (m.link ea uz).symm.trans ((m.link et uz).trans (row z))
  rintro rfl
  exact ⟨_,ea,fun _ => Iff.rfl⟩

theorem rl_one_hit (one : rl_once Q e o) (ra : Radial Q e a) :
    a=o ∨ (∃ M N, rl_pair Q M N ∧ M e a) ∧ ∀ b, SameRow Q a b → b=a := by
  rcases one a ra with eq|⟨M,N,m,h⟩
  · exact .inl eq
  obtain ⟨u,eu⟩ := m.1.1 e
  have ea : M e a := (show u=a from (h u).mp ⟨_,eu,fun _ => Iff.rfl⟩) ▸ eu
  exact .inr ⟨⟨M,N,m,ea⟩,fun _ row => (h _).mp ⟨a,ea,row⟩⟩

theorem rl_once_commute (p : Spine Q e f o) (one : rl_once Q e o) : Abelian Q e f := by
  intro a b d ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases rl_one_hit one ra with eq|⟨⟨M,N,m,ea⟩,_⟩
  · subst a
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  have cov : Covers M := ⟨m.1.1,m.1.2.1⟩
  have read {x y u v : X} (xu : M x u) (yv : N y v) := (m.2.2 xu yv).1
  have par := pr_parallel p.symmetric cov m.2.1 read
  have oo := pr_fixes p.origin (fun r s => p.axis r s) cov m.2.1 read
  obtain ⟨v,ev⟩ := m.2.1.1 e
  exact pr_central p par oo ea (fun xy => read xy ev) ab

theorem rl_once_edge (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (one : rl_once L e o) (ho : Origin L o) (ax : AxisOrbit K e o)
    (joint : rl_detect L e f) (near : lg_near K e) (xy : L x y) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  obtain ⟨_,ex⟩ := rl_axis_hit g xy
  obtain ⟨_,pt,et⟩ := rn_raw_probe g part ho ax.1 ex
  have rot := rn_raw_orient g part joint ho ax.1 near ex
  obtain ⟨i,pi,w,read,det⟩ := rl_get_trial g part ho ax joint rot et pt
  obtain ⟨site,p⟩ := rl_site read part det w (fun z => z _ et)
  have a := rl_observed read w site p
  exact ⟨i,pi,datum_returns_at (a.datum (a.recognized_iff.mpr (rl_once_commute p one)))⟩

theorem rl_one_return (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    OrbitEquation K e f o ∧ ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  have rad {a} (ra : Radial L e a) : a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a := by
    rcases rl_one_hit one ra with eq|⟨⟨_,_,m,ea⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨⟨_,_,rl_lift g part m,ea⟩,pin⟩
  obtain ⟨ho,live⟩ := rl_at_origin g part (fun h => (rad h).imp id And.left) miss
  have ax := rl_axes_from rad ho live
  have joint := rl_global g part ho live ax test
  have near := rn_raw_near g part joint ho ax.1 (rl_pivot g part ho ax test)
  have edge := fun x y => rl_once_edge g part one ho ax joint near (x:=x) (y:=y)
  have eq := rl_saturate g joint edge
  exact ⟨eq,ob_supported (K:=K) (e:=e) (o:=o) (f:=f) ⟨eq,ax.1,ho,live,edge⟩ part⟩

theorem rl_ordinary :
    WholeComparison K ↔ (∀ x, ob_occurs K x) ∧
      ∃ e f o, Agree K (JointRead K e f o) ∧ ¬ K e e e ∧ rl_once L e o ∧ rl_patch L e f := by
  constructor
  · intro q
    obtain ⟨e,f,o,r⟩ := comparison_one.mp q
    exact ⟨ob_all r,e,f,o,r.read,ob_missed r,rl_once_of r,rl_patch_of r⟩
  rintro ⟨part,e,f,o,g,miss,one,test⟩
  obtain ⟨_,_,_,r⟩ := rl_one_return g part miss one test
  exact datum_full r.datum

#print axioms rl_once
#print axioms rl_once_of
#print axioms rl_one_hit
#print axioms rl_once_commute
#print axioms rl_once_edge
#print axioms rl_one_return
#print axioms rl_ordinary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
