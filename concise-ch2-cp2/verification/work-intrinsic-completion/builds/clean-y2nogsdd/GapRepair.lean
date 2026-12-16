import GapAddresses

/- Separate the three original repair clauses in a recovered frame.
   The rule for the grid alone is enough to force all three. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile


open NativeClosureProof (Holds Interpretation)

theorem restore_needs {V : Interpretation} {n : Nat} {xs : List Nat}
    (idx : LocalCheck.fetch rules n = some (xs,n))
    (h : Restore V n) (hn : V n) : Holds V xs := by
  obtain ⟨ys,_,good,ok⟩ := h hn
  unfold LocalCheck.check at ok
  rw [LocalCheck.run,idx] at ok
  cases u : LocalCheck.includes ys xs with
  | true => exact fun j mem => good j (LocalCheck.includes_iff.mp u j mem)
  | false =>
    change (match (if LocalCheck.includes ys xs then some (n::ys) else none) with
      | none => false | some zs => LocalCheck.includes zs [n]) = true at ok
    rw [u] at ok
    exact Bool.noConfusion ok

theorem restore_grid_iff (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) :
    let P := Links K
    Restore (meaning P e f i) 1 ↔ InfiniteEquation (unionMeaning P e f i) := by
  intro P
  constructor
  · intro h
    have t := phase_turning s twin u
    have v : NativeIncidenceDiagram.PointGround P e f i :=
      restore_needs (n:=1) (xs:=[16]) rfl h t.panel.moves.grid 16 (.head _)
    exact (address_thirteen_iff s twin u).mp
      ((union_original (by decide : 13<17)).mpr v.limits)
  exact fun h => h.geometry.2.1

theorem restore_fork (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) :
    Restore (meaning (Links K) e f i) 15 := by
  have t := phase_turning s twin u
  intro _
  refine ⟨[1,2,3,4,5],fun h => Bool.noConfusion
    (show false=true from LocalCheck.present_iff.mpr h),?_,rfl⟩
  intro n h
  cases h with
  | head => exact t.panel.moves.grid
  | tail _ h => cases h with
    | head => exact t.panel.moves.diagonal
    | tail _ h => cases h with
      | head => exact t.panel.moves.rise
      | tail _ h => cases h with
        | head => exact t.panel.moves.shear
        | tail _ h => cases h with
          | head => exact t.panel.reflection
          | tail _ h => nomatch h

theorem failed_repairs (s : OrbitSource K e f o) (twin : TwinRepresentative (Links K) e f)
    (u : CoordinateRecovery (Links K) e f o i) (nc : ¬ Continuity.Cover (Links K) e) :
    let V := meaning (Links K) e f i
    Restore V 15 ∧ ¬ Restore V 1 ∧ ¬ Restore V 14 := by
  obtain ⟨_,v14,no7,no13,_⟩ := missed_addresses s twin u nc
  exact ⟨restore_fork s twin u,
    fun h => no13 ((address_thirteen_iff s twin u).mpr ((restore_grid_iff s twin u).mp h)),
    fun h => no7 ((union_original (by decide : 7<17)).mpr
      (restore_needs (n:=14) (xs:=[0,1,2,3,4,5,6,7]) rfl h
        ((union_original (by decide : 14<17)).mp v14) 7 (LocalCheck.present_iff.mp rfl)))⟩

#print axioms restore_needs
#print axioms restore_grid_iff
#print axioms restore_fork
#print axioms failed_repairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
