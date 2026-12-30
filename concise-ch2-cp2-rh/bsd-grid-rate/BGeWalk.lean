import BGeRestore

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Pull the spaced difference through the passes above it. -/
theorem bge_walk (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G) (path : BORepeat Q e o G i H) :
    ∃ I, BORepeat Q e o F i I ∧ BSpDiff Q e o p I H := by
  refine (path (fun i H => BOData Q e o H ∧
    ∃ I, BORepeat Q e o F i I ∧ BSpDiff Q e o p I H)
    (fun _ io => ⟨out,F,bo_begin io,rel⟩) ?_).2
  rintro _ _ _ ⟨data,I,left,diff⟩ step
  exact ⟨bo_repeat_data w data,_,bo_more left step,
    bsp_diff_pass w (bo_layer w src left).2 data hp diff⟩

/-- Compare the next divisor totals after keeping the specified support. -/
def BGeRead (Q : X → X → Prop) (e o : X) (C : X → Prop) (F : X → X → Prop) (a b : X) : Prop :=
  BGeRate Q e o a b (BODiv Q e o (BFsKeep Q o C F))

theorem bge_cross (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (diff : BSpDiff Q e o p F G)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ap : am_mul Q e o a p v) (db : am_mul Q e o d b u)
    (rate : BGeRead Q e o C G a b) : BGeRead Q e o C F v u := by
  have left := bfs_keep w src ok
  have right := bfs_keep w out ok
  exact bge_pass w (bo_repeat_data w left) (bo_repeat_data w right) hp hd de
    (bsp_diff_pass w left right hp (bfs_diff w hp ok stable diff)) ha hb db ap rate

/-- If a prime is cut after i passes, moving that cut back to the
    original row introduces one factor p/(p-1) for each of the i passes. -/
def BGeChange (Q : X → X → Prop) (e o p d i : X) (C : X → Prop) (F G : X → X → Prop) : Prop :=
  ∀ a b, rc_count Q e o a → rc_count Q e o b → BGeRead Q e o C F a b →
    ∃ x y v u, rpow_at Q e o p i x ∧ rpow_at Q e o d i y ∧
      am_mul Q e o a x v ∧ am_mul Q e o b y u ∧ BGeRead Q e o C G v u

theorem bge_change (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (diff : BSpDiff Q e o p F G)
    (next : IntrinsicSum Q i e j) (more : BGeChange Q e o p d i C F H) :
    BGeChange Q e o p d j C G H := by
  intro a b ha hb rate
  obtain ⟨r,hr,ap⟩ := cd_mul w ha hp.1
  obtain ⟨s,hs,bd⟩ := cd_mul w hb hd
  have old := bge_cross w src out hp hd de ok stable diff ha hb ap (aq_comm w bd (cd_axis w hd)) rate
  obtain ⟨x,y,v,u,px,dy,rx,sy,last⟩ := more r s hr hs old
  obtain ⟨X₁,_,pX⟩ := cd_mul w hp.1 (bmo_count w hp.1 px)
  obtain ⟨Y₁,_,dY⟩ := cd_mul w hd (bmo_count w hd dy)
  exact ⟨X₁,Y₁,v,u,rpow_succ px next pX,rpow_succ dy next dY,
    bhc_assoc w ap pX rx,bhc_assoc w bd dY sy,last⟩

#print axioms bge_walk
#print axioms BGeRead
#print axioms bge_cross
#print axioms BGeChange
#print axioms bge_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
