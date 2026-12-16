import Init.Prelude
import Init.Data.Nat.Basic
import SignedRevisit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A larger finite target retains the very same representatives,
    both labels at each pair, and the common bound. -/
theorem hs_keep_store {S T U : X → Prop} (stage : cl_larger K S T)
    (fin : Batch U) (incl : ∀ x, T x → U x) : cl_larger K S U := by
  obtain ⟨_,step,y,top,out,F,get,unique,sep,read⟩ := stage
  refine ⟨fin,fun x h => incl x (step x h),y,top,out,F,get,unique,sep,?_⟩
  intro i x g
  obtain ⟨l,m,tx,fresh,s,t,ts,tt,xy,yx,same,back⟩ := read i x g
  exact ⟨l,m,incl x tx,fresh,s,t,incl s ts,incl t tt,xy,yx,same,back⟩

/-- A run may introduce the points in any order. Retention and pointwise
    coverage imply eventual permanent coverage of every finite state. -/
theorem hs_stage_cover {W : Nat → X → Prop}
    (keep : ∀ n x, W n x → W (n+1) x) (seen : ∀ x, ∃ n, W n x)
    (S : X → Prop) (fs : Batch S) :
    ∃ m, ∀ n, m ≤ n → ∀ x, S x → W n x := by
  have stays {m n : Nat} (h : m ≤ n) (x : X) (hx : W m x) : W n x := by
    induction h with
    | refl => exact hx
    | step _ ih => exact keep _ x ih
  obtain ⟨U,fin,eq⟩ := fs
  have packed : ∃ m, ∀ n, m ≤ n → ∀ x, U x → W n x := by
    refine fin (fun V => ∃ m, ∀ n, m ≤ n → ∀ x, V x → W n x)
      ⟨0,fun _ _ _ bad => bad.elim⟩ ?_
    rintro V a ⟨m,all⟩
    obtain ⟨j,h⟩ := seen a
    refine ⟨m+j,?_⟩
    rintro n lt x (hx|rfl)
    · exact all n (Nat.le_trans (Nat.le_add_right m j) lt) x hx
    exact stays (Nat.le_trans (Nat.le_add_left j m) lt) _ h
  obtain ⟨m,all⟩ := packed
  exact ⟨m,fun n lt x sx => all n lt x ((eq x).mp sx)⟩

/-- Individual, possibly delayed returns imply that every nonempty
    finite stage eventually has all its comparisons stored together.
    Every sufficiently late stage still qualifies. -/
theorem hs_stage_sync (r : ReturnsAt K e f o) {W : Nat → X → Prop}
    (fin : ∀ i, Batch (W i))
    (keep : ∀ n x, W n x → W (n+1) x) (seen : ∀ x, ∃ n, W n x) :
    hs_revisit K e W ↔
      ∀ i, (∃ x, W i x) → ∃ m, ∀ n, m ≤ n → cl_larger K (W i) (W n) := by
  have cover : ∀ S : X → Prop, Batch S → ∃ j, ∀ w, S w → W j w := by
    intro S fs
    obtain ⟨m,all⟩ := hs_stage_cover keep seen S fs
    exact ⟨m,all m (Nat.le_refl m)⟩
  apply ((hs_revisit_iff r fin cover).trans (hs_heat_full r)).trans
  constructor
  · intro full i live
    obtain ⟨T,g⟩ := cl_extend r full (fin i) live
    obtain ⟨m,all⟩ := hs_stage_cover keep seen T g.1
    exact ⟨m,fun n lt => hs_keep_store g (fin n) (all n lt)⟩
  rintro grow D dil ⟨a,b,c,d,u,v,l,h,hit⟩
  obtain ⟨i,all⟩ := cover _ (Release.insert d (Release.insert c
    (Release.insert b (Release.single a))))
  have ia := all a (.inl (.inl (.inl rfl)))
  have ib := all b (.inl (.inl (.inr rfl)))
  have ic := all c (.inl (.inr rfl))
  have id' := all d (.inr rfl)
  obtain ⟨m,after⟩ := grow i ⟨a,ia⟩
  obtain ⟨_,_,y,_,_,F,get,_,_,read⟩ := after m (Nat.le_refl m)
  obtain ⟨x,g⟩ := get u v ⟨a,b,ia,ib,l⟩ ⟨c,d,ic,id',h⟩
  obtain ⟨_,_,_,_,s,t,_,_,xy,yx,same,_⟩ := read _ _ g
  exact ⟨x,y,s,t,xy,yx,(same D dil).mp hit⟩

#print axioms hs_keep_store
#print axioms hs_stage_cover
#print axioms hs_stage_sync
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
