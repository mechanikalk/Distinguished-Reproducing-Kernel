import RelationalRead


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

/-- Only the radial points are tested. A paired motion is
    admissible here by binary probes, with no K-label test. -/
def rl_round (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ z, ∀ b,
    (∃ M N, rl_pair Q M N ∧ M e z ∧ M z b) ↔ b=a

theorem rl_round_of (r : ReturnsAt K e f o) (rep : lg_repeat K e o) : rl_round L e o := by
  intro a ra
  rcases rep a ⟨_,ra,fun _ => Iff.rfl⟩ with eq|⟨z,p⟩
  · exact .inl eq
  refine .inr ⟨z,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨M,N,m,ez,zb⟩
    exact (p b).mp ⟨M,N,rl_lift (OrbitEquation.read r.2) (ob_all r) m,ez,zb⟩
  intro eq
  obtain ⟨M,N,m,ez,zb⟩ := (p b).mpr eq
  exact ⟨M,N,rl_old r m,ez,zb⟩

theorem rl_more (m : rl_pair L M N) :
    rl_pair L (fun x y => ∃ v, M x v ∧ SameRow L v y) N := by
  refine ⟨⟨?_,?_,?_⟩,m.2.1,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := m.1.1 x
    exact ⟨y,y,xy,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,xy⟩ := m.1.2.1 y
    exact ⟨x,y,xy,fun _ => Iff.rfl⟩
  · rintro x y ⟨v,xv,row⟩ k
    refine (m.1.2.2 xv k).trans ⟨?_,?_⟩
    · rintro ⟨a,r,h⟩
      exact ⟨a,r,fun t => (h t).trans (row t)⟩
    rintro ⟨a,r,h⟩
    exact ⟨a,r,fun t => (h t).trans (row t).symm⟩
  rintro x y a b ⟨v,xv,row⟩ yb
  obtain ⟨fwd,bwd⟩ := m.2.2 xv yb
  have one : SameRow L b b := fun _ => Iff.rfl
  exact ⟨fun D d => (fwd D d).trans (total_probe_rows links_swap row one D d),
    fun D d => (bwd D d).trans (total_probe_rows links_swap one row D d)⟩

theorem rl_axis (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ra : Radial L e a) :
    a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a := by
  rcases rep a ra with eq|⟨z,p⟩
  · exact .inl eq
  obtain ⟨M,N,m,ez,za⟩ := (p a).mpr rfl
  have k := rl_lift g part m
  refine .inr ⟨pair_then ⟨_,_,k,ez⟩ ⟨_,_,k,za⟩,?_⟩
  intro b row
  exact (p b).mp ⟨_,_,rl_more m,⟨_,ez,fun _ => Iff.rfl⟩,_,za,row⟩

theorem rl_axes_from
    (rad : ∀ {a}, Radial L e a → a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a)
    (ho : Origin L o) (ne : ¬ Origin L e) : AxisOrbit K e o := by
  have cover (x : X) (a : Aligned L e x) : x=o ∨ Partner K e x := by
    obtain ⟨a,ra,row⟩ := a
    rcases rad ra with eq|⟨pa,pin⟩
    · subst a
      have hx : Origin L x := fun t h => ho t ((row t).mpr h)
      exact .inl ((rad (zero_axis hx)).resolve_right (fun w => w.1.live ne hx))
    exact .inr ((pin x row).symm ▸ pa)
  refine ⟨cover,?_⟩
  intro a b ea eb
  obtain ⟨c,r,row⟩ := (pair_then (pair_back ea) eb).aligned
  obtain ⟨d,rd,db⟩ := eb.aligned
  have pin := ((rad rd).resolve_left (fun eq =>
    eb.live ne (fun t h => ho t (eq ▸ (db t).mpr h)))).2
  have h := pin b db
  have j := pin c (fun t => (db t).trans (row t).symm)
  exact (j.trans h.symm) ▸ r

theorem rl_axes (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (rep : rl_round L e o) (ho : Origin L o) (ne : ¬ Origin L e) : AxisOrbit K e o :=
  rl_axes_from (fun h => rl_axis g part rep h) ho ne

#print axioms rl_round
#print axioms rl_round_of
#print axioms rl_more
#print axioms rl_axis
#print axioms rl_axes_from
#print axioms rl_axes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
