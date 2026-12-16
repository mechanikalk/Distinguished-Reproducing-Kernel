import PositiveHeat

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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

/-- Distinct depths of iteration have distinct exponents. -/
theorem positive_fresh_exponent {n l : Nat} (lt : n < l) : 2^n < (2^l : Nat) := by
  have step (k : Nat) : 2^k < (2^(k+1) : Nat) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.succ_pos _))
  change Nat.succ n ≤ l at lt
  induction lt with
  | refl => exact step n
  | step _ ih => exact Nat.lt_trans ih (step _)

/-- Each successive square root is a diagonal label at a noncentral point. -/
theorem positive_fresh_stage (r : ReturnsAt K e f o) (ladder : positive_ladder K e)
    (nx : ¬ Origin (Links K) x) (xx : K x x d) (n : Nat) :
    ∃ t y, K y y t ∧ ¬ Origin (Links K) y ∧ Power (Links K) e f t (2^n) d := by
  have p := r.spine
  induction n with
  | zero =>
    have rd := (Cycle.flip r xx xx).1
    exact ⟨d,x,xx,nx,e,⟨rd,rfl⟩,p.unit_left rd⟩
  | succ n ih =>
    obtain ⟨a,z,zz,nz,pow⟩ := ih
    obtain ⟨y,t,u,yy,tt,au⟩ := ladder z a zz
    have sq := (positive_step r zz yy).mp ⟨u,tt,au⟩
    have rt := (product_axes sq).1
    have ny : ¬ Origin (Links K) y := by
      intro zero
      obtain rfl := (ball_compact_unit r yy).mpr zero
      exact nz ((ball_compact_unit r zz).mp (p.incidence.rays.single sq (p.unit_left rt)))
    have two : Power (Links K) e f t 2 a := ⟨t,⟨e,⟨rt,rfl⟩,p.unit_left rt⟩,sq⟩
    refine ⟨t,y,yy,ny,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^n) 2]
    exact multiply_exponents p two pow

/-- At arbitrarily late depths the recovered diagonal differs even in its
    incidence row from every label in the given finite batch. -/
theorem positive_fresh_after (r : ReturnsAt K e f o) (ladder : positive_ladder K e)
    (nx : ¬ Origin (Links K) x) (xx : K x x d) {S : X → Prop} (batch : Batch S)
    (N : Nat) :
    ∃ y t, ∃ k : Nat, N ≤ k ∧ K y y t ∧ ¬ Origin (Links K) y ∧
      Power (Links K) e f t (2^k) d ∧ ∀ s, S s → ¬ SameRow (Links K) t s := by
  let R := fun (n : Nat) (t : X) =>
    ∃ y, K y y t ∧ ¬ Origin (Links K) y ∧ Power (Links K) e f t (2^n) d
  have apart : ∀ n l, n<l → ∀ t u, R n t → R l u → ¬ SameRow (Links K) t u := by
    rintro n l lt t u ⟨y,yy,ny,pt⟩ ⟨_,_,_,pu⟩ same
    obtain rfl := radial_row_pin r.spine (Cycle.flip r yy yy).1 same
    exact (strict_power r yy ny (positive_fresh_exponent lt) pt pu).2 rfl
  have p := r.spine
  obtain ⟨U,fin,eq⟩ := batch
  let P := fun V : X → Prop => ∀ m : Nat, ∃ k t, m ≤ k ∧ R k t ∧
    ∀ s, V s → ¬ SameRow (Links K) t s
  have many : P U := by
    refine fin P ?_ ?_
    · intro m
      obtain ⟨t,h⟩ := positive_fresh_stage r ladder nx xx m
      exact ⟨m,t,Nat.le_refl m,h,fun _ hs => hs.elim⟩
    intro V a ih m
    obtain ⟨k,t,le,rt,fresh⟩ := ih m
    obtain ⟨u,v,ga⟩ := p.cover a
    have axis : Radial (Links K) e t := by
      obtain ⟨_,yy,_⟩ := rt
      exact (Cycle.flip r yy yy).1
    rcases ReversalAxis.scalar_dec p axis ga.1 with hit|miss
    · obtain ⟨j,w,lt,rw,free⟩ := ih (k+1)
      refine ⟨j,w,Nat.le_trans le (Nat.le_of_lt lt),rw,?_⟩
      rintro s (hs|rfl)
      · exact free s hs
      intro same
      have aw : Radial (Links K) e w := by
        obtain ⟨_,yy,_⟩ := rw
        exact (Cycle.flip r yy yy).1
      have wu := (p.incidence.coords p.moves (p.row_zero aw) ga same).1
      exact apart k j lt t w rt rw (by rw [hit,wu]; exact fun _ => Iff.rfl)
    refine ⟨k,t,le,rt,?_⟩
    rintro s (hs|rfl)
    · exact fresh s hs
    exact fun same => miss (p.incidence.coords p.moves (p.row_zero axis) ga same).1
  obtain ⟨k,t,le,⟨y,yy,ny,pow⟩,fresh⟩ := many N
  exact ⟨y,t,k,le,yy,ny,pow,fun s hs => fresh s ((eq s).mp hs)⟩

theorem positive_fresh_diagonal (r : ReturnsAt K e f o) (ladder : positive_ladder K e)
    (nx : ¬ Origin (Links K) x) (xx : K x x d) {S : X → Prop} (batch : Batch S) :
    ∃ y t, ∃ k : Nat, K y y t ∧ ¬ S t ∧ Power (Links K) e f t (2^k) d := by
  obtain ⟨y,t,k,_,yy,_,pow,fresh⟩ := positive_fresh_after r ladder nx xx batch 1
  exact ⟨y,t,k,yy,fun ht => fresh t ht (fun _ => Iff.rfl),pow⟩

#print axioms positive_fresh_exponent
#print axioms positive_fresh_stage
#print axioms positive_fresh_after
#print axioms positive_fresh_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
