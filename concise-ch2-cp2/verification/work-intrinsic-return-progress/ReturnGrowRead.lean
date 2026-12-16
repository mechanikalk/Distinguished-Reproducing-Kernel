import ReturnGrowTime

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


variable {n m : Nat}

/-- Every time can be recognized from the reference axis. Either
    the reading is the sole silent time, or a single positive contact
    distinguishes this time from all others, past and future. -/
theorem gr_read_time (h : gr_return Q e o M) (p : gr_path M x n y) :
    (∀ j z, gr_path M x j z → (sx_quiet Q e z ↔ j=n)) ∨
    ∃ t, Radial Q e t ∧ ∀ j z, gr_path M x j z → (Q z t ↔ j=n) := by
  have b := h.1
  rcases ex_decide b.1 b.2.1 (gr_local b).1 y with ⟨t,r,yt⟩|off
  · right
    refine ⟨t,r,?_⟩
    intro j z q
    have g := (gr_clock h q p).1
    have hit (zt : Q z t) : Same Q e z y := by
      have sym := b.1
      intro w rw
      rcases r with eq|miss
      · subst t
        exact rb_shift_meet sym zt yt w rw
      obtain ⟨_,_,m,et⟩ := (ct_partner (gr_local b) (x:=t) (.inr miss)).resolve_left
        (fun eq => (gr_origin b).1 z (eq ▸ sym _ _ zt))
      obtain ⟨u,ru,row⟩ := (m.1.2.2 et w).mp (total_aligned_flip ⟨w,rw,fun _ => Iff.rfl⟩) |>
        total_aligned_flip
      have lift (v : X) : Q v u ↔ Q v w :=
        ⟨fun k => sym _ _ ((row v).mp (sym _ _ k)),fun k => sym _ _ ((row v).mpr (sym _ _ k))⟩
      exact (lift z).symm.trans ((rb_shift_meet sym zt yt u ru).trans (lift y))
    exact ⟨fun zt => g.mp (hit zt),fun eq => (g.mpr eq t r).mpr yt⟩
  left
  intro j z q
  have g := (gr_clock h q p).1
  exact ⟨fun hv => g.mp fun t r =>
    ⟨fun k => (hv t r k).elim,fun k => (off t r k).elim⟩,
    fun eq t r k => off t r ((g.mpr eq t r).mp k)⟩

/-- Two distinct positions always exhibit a specific changed comparison. -/
theorem gr_difference (h : gr_return Q e o M) (p : gr_path M x n y)
    (q : gr_path M x m z) (ne : n≠m) :
    ∃ t, Radial Q e t ∧ ((Q y t ∧ ¬ Q z t) ∨ (Q z t ∧ ¬ Q y t)) := by
  rcases gr_read_time h p with off|⟨t,r,hit⟩
  · have b := h.1
    obtain ⟨t,r,zt⟩ := (ex_decide b.1 b.2.1 (gr_local b).1 z).resolve_right
      fun quiet => ne ((off _ _ q).mp quiet).symm
    exact ⟨t,r,.inr ⟨zt,(off _ _ p).mpr rfl t r⟩⟩
  exact ⟨t,r,.inl ⟨(hit _ _ p).mpr rfl,fun k => ne ((hit _ _ q).mp k).symm⟩⟩

#print axioms gr_read_time
#print axioms gr_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
