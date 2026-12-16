import HamiltonClock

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

variable {n m : Nat}

/-- Each index has a specific radial reading, with at most one time
when that reading is total silence. -/
theorem hqm_read_time (h : uc_base Q e o M) (p : gr_path M x n y) :
    (∀ j z, gr_path M x j z → (sx_quiet Q e z ↔ j=n)) ∨
    ∃ t, Radial Q e t ∧ ∀ j z, gr_path M x j z → (Q z t ↔ j=n) := by
  have b := h
  rcases ex_decide b.1 b.2.1 (uc_initial b).1 y with ⟨t,r,yt⟩|off
  · right
    refine ⟨t,r,?_⟩
    intro j z q
    have g := (hqm_clock h q p).1
    have hit (zt : Q z t) : Same Q e z y := by
      have sym := b.1
      intro w rw
      rcases r with eq|miss
      · subst t
        exact rb_shift_meet sym zt yt w rw
      obtain ⟨_,_,m,et⟩ := (ct_partner (uc_initial b) (x:=t) (.inr miss)).resolve_left
        (fun eq => (uc_stage b).2.1 z (eq ▸ sym _ _ zt))
      obtain ⟨u,ru,row⟩ := (m.1.2.2 et w).mp (total_aligned_flip ⟨w,rw,fun _ => Iff.rfl⟩) |>
        total_aligned_flip
      have lift (v : X) : Q v u ↔ Q v w :=
        ⟨fun k => sym _ _ ((row v).mp (sym _ _ k)),fun k => sym _ _ ((row v).mpr (sym _ _ k))⟩
      exact (lift z).symm.trans ((rb_shift_meet sym zt yt u ru).trans (lift y))
    exact ⟨fun zt => g.mp (hit zt),fun eq => (g.mpr eq t r).mpr yt⟩
  left
  intro j z q
  have g := (hqm_clock h q p).1
  exact ⟨fun hv => g.mp fun t r =>
    ⟨fun k => (hv t r k).elim,fun k => (off t r k).elim⟩,
    fun eq t r k => off t r ((g.mpr eq t r).mp k)⟩

/-- From the origin, silence occurs at time zero. Each later index
has its own positive contact, absent at every other index. -/
theorem hqm_fresh (h : uc_base Q e o M) (n : Nat) :
    ∃ y t, gr_path M o (n+1) y ∧ Radial Q e t ∧ Q y t ∧
      (∀ z, gr_past Q M o n z → ¬ Q z t) ∧
      ∀ j z, gr_path M o j z → (Q z t ↔ j=n+1) := by
  obtain ⟨y,p⟩ := hqm_total h o (n+1)
  obtain ⟨t,r,test⟩ := (hqm_read_time h p).resolve_left (fun off =>
    Nat.noConfusion (((off 0 o (gr_start _ _)).mp
      (fun k _ => (uc_stage h).2.1 k)).symm))
  refine ⟨y,t,p,r,(test _ _ p).mpr rfl,?_,test⟩
  rintro z ⟨i,w,le,q,row⟩ zt
  have eq := (test i w q).mp ((row t).mpr zt)
  subst i
  exact Nat.not_succ_le_self n le

#print axioms hqm_read_time
#print axioms hqm_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
