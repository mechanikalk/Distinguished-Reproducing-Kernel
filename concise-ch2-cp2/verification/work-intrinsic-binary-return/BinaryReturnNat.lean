import BinaryReturnUnit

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

/-- If two powers land on a live diagonal, their exponents coincide.
    Raising the result to the two powers in opposite order gives
    identical outputs. Strict growth on that diagonal forces the indices. -/
theorem bn_unique_degree (r : ReturnsAt K e f o) (row : K x x d)
    (nx : ¬ Origin (Links K) x) (rt : Radial (Links K) e t)
    {n m : Nat} (hn : Power (Links K) e f t n d)
    (hm : Power (Links K) e f t m d) : n=m := by
  have p := r.spine
  have rd := (norm_square_fixed p (Temperature.diagonal r row).1).1
  obtain ⟨a,da,_,_⟩ := powers p rd n
  obtain ⟨b,db,_,_⟩ := powers p rd m
  have ta : Power (Links K) e f t (n*m) a :=
    (Nat.mul_comm m n) ▸ Temperature.multiply_exponents p hm da
  obtain ⟨_,_,_,only⟩ := powers p rt (n*m)
  have eq := (only _ ta).trans (only _ (Temperature.multiply_exponents p hn db)).symm
  exact Nat.le_antisymm
    (Nat.le_of_not_gt (fun lt => (Temperature.strict_power r row nx lt db da).2 eq.symm))
    (Nat.le_of_not_gt (fun lt => (Temperature.strict_power r row nx lt da db).2 eq))

/-- Recover the exponent of the diagonal answer at the first mark
    from a doubled unit and the observed comparison. -/
theorem bn_unit_degree (r : ReturnsAt K e f o)
    (two : Plus (Links K) e f e e t) (cell : K e e d) (n : Nat) :
    Power (Links K) e f t n d ↔ n=3 := by
  have p := r.spine
  obtain ⟨u,tt⟩ := p.product two.1 two.1
  obtain ⟨v,ut⟩ := p.product (product_axis tt) two.1
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) tt
  have eight := p.left_dist two (p.unit_right four.1) (p.unit_right four.1) ut
  obtain ⟨t',u',d',first,second,third,_,row,_⟩ := Temperature.first r
  obtain rfl := p.incidence.single p.moves two first
  obtain rfl := p.incidence.single p.moves four second
  obtain rfl := p.incidence.single p.moves eight third
  obtain rfl := datum_functional r.datum _ _ _ _ cell row
  have cube : Power (Links K) e f t 3 d :=
    ⟨u,⟨t,⟨e,⟨two.1,rfl⟩,p.unit_left two.1⟩,tt⟩,ut⟩
  exact ⟨fun pow => bn_unique_degree r cell r.active two.1 pow cube,fun eq => eq.symm ▸ cube⟩

/-- The marks and answers arise from the binary return itself. -/
theorem bn_nat_degree (h : br_law Q e f o) (one : rl_once Q e o) :
    let A := br_table Q e f o
    ∃ i t d, Partner A f i ∧ ReturnsAt A e i o ∧ Plus (Links A) e i e e t ∧ A e e d ∧
      ∀ n : Nat, Power (Links A) e i t n d ↔ n=3 := by
  obtain ⟨i,pi,r⟩ := br_single h one
  obtain ⟨t,_,d,two,_,_,_,row,_⟩ := Temperature.first r
  exact ⟨i,t,d,pi,r,two,row,bn_unit_degree r two row⟩

#print axioms bn_unique_degree
#print axioms bn_unit_degree
#print axioms bn_nat_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

