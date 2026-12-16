import ReturnCoDatum
import ReturnCoSingle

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

theorem co_exact_product (p : sc_pair Q H J) (d : Bridge Q Q D)
    (n : rs_natural Q D H) (a : Chain (Chain D H) (Chain D H) x y)
    (b : Chain (Chain D D) (Chain H H) x z) : SameRow Q y z := by
  obtain ⟨i,⟨r,xr,ri⟩,l,il,ly⟩ := a
  obtain ⟨k,⟨s,xs,sk⟩,v,kv,vz⟩ := b
  obtain ⟨u,su⟩ := p.1.1 s
  have eq := (ge_rows p ri su).mp (d.same_row xr xs)
  obtain ⟨j,uj⟩ := d.left u
  have lj := (ir_push_row d il uj).mp eq
  have jv := n sk su uj kv
  exact (ge_rows p ly vz).mp (fun t => (lj t).trans (jv t))

/-- For a tested symmetry, even pairs never chosen in a trial agree on
all rows and columns at every start, including different names of a row. -/
theorem co_universal (g : co_process Q e o G) (d : Bridge Q Q D)
    (s : co_trials Q e o D) (p : sc_pair Q H J)
    (a : Chain (Chain D H) (Chain D H) x y)
    (b : Chain (Chain D D) (Chain H H) x z) :
    ∀ k, Q y k ↔ Q z k :=
  co_exact_product p d (co_every g d s p) a b

/-- After recovery D itself may have a different incidence partner. -/
theorem co_two_pairs (g : co_process Q e o G) (d : sc_pair Q D T) (p : sc_pair Q H J)
    (a : Chain (Chain D H) (Chain D H) x y)
    (b : Chain (Chain D D) (Chain H H) x z) : SameRow Q y z := by
  obtain ⟨old,c⟩ := co_return g
  have atRef := ge_axis_of old c
  obtain ⟨i,⟨r,xr,ri⟩,l,il,ly⟩ := a
  obtain ⟨k,⟨s,xs,sk⟩,v,kv,vz⟩ := b
  obtain ⟨u,su⟩ := p.1.1 s
  obtain ⟨j,uj⟩ := d.1.1 u
  have lu := (ge_rows d il uj).mp ((ge_rows p ri su).mp (sc_row d xr xs))
  have jv := ge_commute g.1 (ex_live_e g.1 g.2.1) (co_ne g) atRef d (rs_cross old c d)
    p (x:=s) (y:=j) (z:=v) ⟨u,su,uj⟩ ⟨k,sk,kv⟩
  exact (ge_rows p ly vz).mp (fun t => (lu t).trans (jv t))

variable {L : X → X → X → Prop}

theorem co_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∃ o D M, co_test Q e o D M ∧ Equivalent (ProbeHit Q D) (Links K) ∧
        tr_step (ProbeHit Q D) e o M ∧ sc_read (ProbeHit Q D) e o (fun H => Chain H H) ∧
        ∀ x i, ∃ j y t, (j=i+1 ∨ j=i+2) ∧ gr_path M x j y ∧ Radial (ProbeHit Q D) e t ∧
          ProbeHit Q D y t ∧ ∀ z, gr_past (ProbeHit Q D) M x i z → ¬ ProbeHit Q D z t) ∧
      (∃ a D M, co_test (Links K) e a D M) ∧ (∃ b D M, co_test (Links L) e b D M) ∧
      Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) ∧
      (∀ (Y : Type) (R : Y → Y → Prop), co_datum R ↔ pj_datum R) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E : Y) (A B : Y → Y → Y → Prop),
        rf_solution R E A B ↔ (∃ O D M, co_test R E O D M) ∧
          Agree A (Dual R E true) ∧ Agree B (Dual R E false)) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E O : Y) (M : Y → Y → Prop),
        co_process R E O M ↔ er_process R E O M) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  obtain ⟨o,D,M,u⟩ := co_invert h
  obtain ⟨p,q,_,_,a,b⟩ := rf_again h
  obtain ⟨_,step,_,_,_,_,_,_,_,read,_⟩ := er_joint (co_forward u.2.2)
  refine ⟨⟨o,D,M,u,(lm_output (er_marked.mp ⟨M,co_marked.mp u⟩) h).1,step,read,?_⟩,
    co_invert p,co_invert q,a,b,fun _ _ => co_projective,fun _ _ _ _ _ => co_equation,fun _ _ _ _ _ => co_equivalent,fold⟩
  intro x i
  obtain ⟨j,y,t,win,path,rt,hit,old,_⟩ := er_past (co_motion.mp u.2.2) x i
  exact ⟨j,y,t,win,path,rt,hit,old⟩

#print axioms co_exact_product
#print axioms co_universal
#print axioms co_two_pairs
#print axioms co_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
