import ScriptSignEntry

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
open NativeIncidencePlane (Power)


open Positive ReversalAxis

open ScriptSign

/-- At any single point, one reading with an odd power of the diagonal
    and an even power of its weight supplies the represented square root.
    The identity is (d^(n+1) w^m)^2 = d. -/
theorem joint_closure_root (r : ReturnsAt K e f o) (cell : K x x d)
    {n m : Nat} (res : Temperature.Response K e f x (n+n+1) (m+m) w) :
    ∃ t, SquareValue (Links K) e f t ∧ Times (Links K) e f t t d := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  obtain ⟨sw,b,a,c,xx,da,wc,ac⟩ := res
  obtain rfl := datum_functional r.datum _ _ _ _ xx cell
  have rd := Range.paired_output r cell
  have rw := (norm_square_fixed p sw).1
  obtain ⟨u,du,ru,_⟩ := Temperature.powers p rd (n+1)
  obtain ⟨v,wv,rv,_⟩ := Temperature.powers p rw m
  obtain ⟨t,uv⟩ := p.product ru rv
  have st := square_product p (unit_central comm) (Temperature.at_power r cell du).1
    (Temperature.rational_nonnegative p comm sw wv) uv
  obtain ⟨z,ad⟩ := p.product (product_axes ac).1 rd
  have dz : Power (Links K) e f b (n+n+1+1) z := ⟨a,da,ad⟩
  obtain ⟨l,uu⟩ := p.product ru ru
  obtain ⟨j,vv⟩ := p.product rv rv
  have ll : Power (Links K) e f b (n+n+1+1) l := by
    have eq : (n+1)+(n+1) = n+n+1+1 := congrArg Nat.succ (Nat.succ_add n n)
    exact eq ▸ Temperature.add_exponents p du du uu
  obtain ⟨_,_,_,only⟩ := Temperature.powers p rd (n+n+1+1)
  obtain rfl := (only _ ll).trans (only _ dz).symm
  obtain ⟨_,_,_,one⟩ := Temperature.powers p rw (m+m)
  obtain rfl := (one _ (Temperature.add_exponents p wv wv vv)).trans (one _ wc).symm
  exact ⟨_,st,product_rectangle p comm uv uv uu vv
    (p.associate (comm ad) ac (p.unit_right rd))⟩

/-- The indices, the weight and even the temperature may vary by point.
    Every successful test can be made strictly below the ceiling. -/
theorem joint_closure_temperature (r : ReturnsAt K e f o) (x : X) :
    (∃ w, Temperature.Response K e f x 3 2 w) ↔
    ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
      Temperature.Response K e f x (n+n+1) (m+m) w := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨1,1,w,Nat.le.refl,Nat.le.refl,h⟩
  rintro ⟨n,m,w,_,_,resp⟩
  obtain ⟨_,_,cell,_⟩ := rises r x
  exact (ordered_heat_cell r cell).mpr (joint_closure_root r cell resp)

/-- A positive reproducing mixture and the variable thermal test
    suffice for the two simultaneous square roots on every linked pair. -/
theorem joint_closure_thermal_iff (r : ReturnsAt K e f o) (rep : positive_return K e f) :
    script_sign_history K ↔
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w := by
  refine ((script_sign_history_iff r).trans
    ((positive_complete r rep).trans (positive_ladder_iff r))).trans ?_
  exact ⟨fun h x => (joint_closure_temperature r x).mp (h x),
    fun h x => (joint_closure_temperature r x).mpr (h x)⟩

#print axioms joint_closure_root
#print axioms joint_closure_temperature
#print axioms joint_closure_thermal_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
