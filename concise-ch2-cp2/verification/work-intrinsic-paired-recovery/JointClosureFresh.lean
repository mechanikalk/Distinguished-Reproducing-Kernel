import JointClosureHeat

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

open _root_.Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate)

theorem joint_closure_rescale (a : Nat) {k l : Nat} (kl : k ≤ l) :
    ∃ n : Nat, n*2^k=a*2^l := by
  induction kl with
  | refl => exact ⟨a,rfl⟩
  | step _ ih =>
    obtain ⟨n,eq⟩ := ih
    refine ⟨2*n,?_⟩
    rw [associate,eq,Nat.pow_succ,Nat.mul_comm 2 (a*_),
      associate]

/-- Fix the response indices before seeing the point or any finite history.
    A new diagonal realizes the requested dyadic reading at a depth beyond
    any prescribed bound. All the old label comparisons remain unchanged. -/
theorem joint_closure_fresh (r : ReturnsAt K e f o) (hist : script_sign_history K)
    (nx : ¬ Origin (Links K) x) (xx : K x x d) {S : X → Prop} (batch : Batch S)
    (a k N : Nat) :
    ∃ y t w, ∃ n l : Nat, N ≤ l ∧ k ≤ l ∧ K y y t ∧
      (∀ s, S s → ¬ SameRow (Links K) t s) ∧
      Power (Links K) e f t (2^l) d ∧
      Temperature.Weight K e f y n w ∧ Temperature.Response K e f x a (2^k) w ∧
      (∀ L, FullReply K L → (∀ i j u, K i j u ↔ L i j u) ∧
        Temperature.Response L e f x a (2^k) w) := by
  have joint := (script_sign_history_iff r).mp hist
  have grow := ((positive_expand_joint r).mp joint).2
  obtain ⟨y,t,l,bound,yy,fresh,pow,weights⟩ := positive_depth r grow nx xx batch (N+k)
  have kl := Nat.le_trans (Nat.le_add_left k N) bound
  obtain ⟨n,eq⟩ := joint_closure_rescale a kl
  obtain ⟨w,wt,all⟩ := weights n
  have resp := (all a (2^k)).mpr eq
  refine ⟨y,t,w,n,l,Nat.le_trans (Nat.le_add_right N k) bound,kl,yy,fresh,pow,wt,resp,?_⟩
  intro L reply
  have agree := MatchesAll.same (datum_full r.datum) reply
  exact ⟨agree,(Temperature.carry r agree).mp resp⟩

/-- An entire common grid of temperatures follows. The reference point
    itself has unit weight on every grid. -/
theorem joint_closure_grid (r : ReturnsAt K e f o) (hist : script_sign_history K)
    (x : X) (a k : Nat) : ∃ w, Temperature.Response K e f x a (2^k) w := by
  have ladder := ((positive_joint_iff r).mp ((script_sign_history_iff r).mp hist)).2
  obtain ⟨d,_,xx,_⟩ := rises r x
  rcases axis_split r.spine (Range.paired_output r xx)
    (show Radial (Links K) e e from .inl rfl) with eq|ne
  · have ox := (Temperature.ball_compact_unit r xx).mp eq
    obtain rfl := r.spine.pin ox
    have pow (n : Nat) : Power (Links K) e f e n e := by
      induction n with
      | zero => exact ⟨.inl rfl,rfl⟩
      | succ _ ih => exact ⟨e,ih,r.spine.unit_left (.inl rfl)⟩
    exact ⟨e,unit_square r.spine,e,e,e,r.1.1 _,pow a,pow _,r.spine.unit_left (.inl rfl)⟩
  have nx := fun h => ne ((Temperature.ball_compact_unit r xx).mpr h)
  obtain ⟨t,y,yy,_,pow⟩ := positive_fresh_stage r ladder nx xx k
  obtain ⟨w,wt,_⟩ := Temperature.weight r y a
  exact ⟨w,positive_weights_response r xx yy pow wt⟩

/-- The strictly subcritical indices b=2^(k+1), a=b+1 can be taken
    arbitrarily far out, even when only four positive cells are required. -/
theorem joint_closure_ceiling (r : ReturnsAt K e f o) :
    script_sign_history K ↔ positive_four K e f o ∧
    ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
      ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  constructor
  · intro hist
    exact ⟨((positive_joint_iff r).mp ((script_sign_history_iff r).mp hist)).1,
      fun x N => ⟨N,Nat.le.refl,joint_closure_grid r hist x _ _⟩⟩
  rintro ⟨four,replies⟩
  refine (script_sign_history_iff r).mpr ((positive_joint_iff r).mpr
    ⟨four,(positive_ladder_iff r).mpr ?_⟩)
  intro x
  obtain ⟨k,_,w,h⟩ := replies x 0
  rw [Nat.pow_succ,Nat.mul_two] at h
  exact (joint_closure_temperature r x).mpr ⟨2^k,2^k,w,Nat.pow_pos (Nat.succ_pos _),
    Nat.le.refl,h⟩

#print axioms joint_closure_rescale
#print axioms joint_closure_fresh
#print axioms joint_closure_grid
#print axioms joint_closure_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
