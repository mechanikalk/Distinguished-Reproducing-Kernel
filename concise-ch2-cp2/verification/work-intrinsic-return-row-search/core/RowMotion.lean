import RowPositive
import RowRatio

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

open Concise.ConstructiveTraceChecker (infer)

/-- Apply the same finite test on each face. Compare the two signed
    columns of the input and output after adding the unit to each,
    both before and after their simultaneous fourth-root movement. -/
def sr_motion (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (φ : NFormula) (d x y a b : X) :=
  sr_step (Links K) e o (sr_limited (Links K) e o φ) x y ∧
  sr_step (Links L) e o (sr_limited (Links L) e o φ) x y ∧
  sr_ratio_shift Q e o K L d x y a b

variable {φ ψ : NFormula} {d a b : X} {n : Nat}

theorem sr_motion_at (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L)
    (hs : Supported φ) (hc : formulaRegisters φ = []) (v : rnum_at Q e o n x) :
    sr_motion Q e o K L φ d x y a b ↔
      rnum_at Q e o (scTurn (scThreshold (fun _ => 0) φ) n) y ∧
      sr_ratio_shift Q e o K L d x y a b := by
  obtain ⟨k,l⟩ := (tl_formula w).mp read
  obtain ⟨u,t⟩ := sr_faces w k l
  have turn {S : X → X → Prop} (g : sr_agree S Q) :=
    sr_turn w g hs (U := sr_limited S e o φ)
      (fun _ _ h => sr_limited_meaning w g hs hc h) v y
  exact ⟨fun h => ⟨(turn u).mp h.1,h.2.2⟩,
    fun h => ⟨(turn u).mpr h.1,(turn t).mpr h.1,h.2⟩⟩

/-- All inputs yield actual comparisons. An unchanged reading is the
    literal unit, and occurs exactly at the minimum accepted weight.
    Below the unit the test at the current input has failed. -/
theorem sr_motion_read (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (v : rnum_at Q e o n x) :
    (∃ y a b, sr_motion Q e o K L φ d x y a b) ∧
    ∀ y a b, sr_motion Q e o K L φ d x y a b →
      (a=b ↔ a=e) ∧ (a=b ↔ x=y) ∧
      (a=b ↔ ∃ p : TraceProof, infer p = some φ ∧ scTrace_weight p = n ∧
        ∀ q, infer q = some φ → n ≤ scTrace_weight q) ∧
      (¬ ro_less Q e o a e ↔ scThreshold (fun _ => 0) φ n = true) := by
  let t := scThreshold (fun _ => 0) φ
  have cx := rnum_count v
  constructor
  · obtain ⟨y,vy⟩ := rnum_total w (scTurn t n)
    obtain ⟨a,b,h⟩ := (sr_ratio_return w read pin pd cx (rnum_count vy)).1
    exact ⟨y,a,b,(sr_motion_at w read hs hc v).mpr ⟨vy,h⟩⟩
  intro y a b m
  obtain ⟨vy,h⟩ := (sr_motion_at w read hs hc v).mp m
  have cy := rnum_count vy
  obtain ⟨same,unit⟩ := (sr_ratio_return w read pin pd cx cy).2 a b h
  have points : SameRow Q x y ↔ x=y :=
    ⟨fun eq => pin (rw_exact pin (rc_axis w cy)) eq,fun eq => eq ▸ am_refl⟩
  have fixed : SameRow Q x y ↔ scTurn t n = n :=
    (rnum_same w v vy).trans ⟨Eq.symm,Eq.symm⟩
  refine ⟨unit,same.trans points,(same.trans fixed).trans (scThreshold_point φ hs hc n),?_⟩
  obtain ⟨u,z,_,_,xu,yz,_,_,before,_⟩ := h
  have order : ro_less Q e o a e ↔ n < scTurn t n :=
    (sr_ratio_order w read cx cy (z := a) ⟨u,z,xu,yz,before⟩).1.trans (rnum_less w v vy)
  constructor
  · intro no
    rcases scTurn_cases t n with ⟨shift,_⟩|⟨le,least⟩
    · exact False.elim (no (order.mpr (shift.symm ▸ Nat.lt_succ_self n)))
    exact scThreshold_grows _ _ hs le least.1
  intro hit lt
  exact Nat.not_lt_of_ge ((scTurn_hit (b := t) hit).2 n hit) (order.mp lt)

/-- Every target sees the very same first budget. An accepted proof
    gives a concrete unchanged reading, and conversely. -/
theorem sr_motion_trace (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (hs : Supported φ) (hc : formulaRegisters φ = []) :
    (∃ x y a, sr_motion Q e o K L φ d x y a a) ↔
      ∃ p : TraceProof, infer p = some φ := by
  obtain ⟨k,l⟩ := (tl_formula w).mp read
  have g := (sr_faces w k l).1
  constructor
  · rintro ⟨x,y,a,m⟩
    obtain ⟨n,v⟩ := rnum_cover ((sr_count g e o x).mp m.1.1)
    obtain ⟨p,t,_⟩ := ((sr_motion_read w read pin pd hs hc v).2 y a a m).2.2.1.mp rfl
    exact ⟨p,t⟩
  intro proof
  obtain ⟨p,t,_,least⟩ := scThreshold_best φ hs hc ((scThreshold_trace φ hs hc).mpr proof)
  obtain ⟨x,v⟩ := rnum_total w (scTrace_weight p)
  obtain ⟨⟨y,a,b,m⟩,info⟩ := sr_motion_read w read pin pd hs hc v
  have ab := (info y a b m).2.2.1.mpr ⟨p,t,rfl,least⟩
  subst b
  exact ⟨x,y,a,m⟩

/-- Pointwise equality of tests suffices. There is no use of equality
    between functions or predicates in this transfer. -/
theorem sr_step_transfer {U V : X → Prop}
    (same : ∀ z, rc_count R e o z → (U z ↔ V z))
    (h : sr_step R e o U x y) : sr_step R e o V x y := by
  rcases h with ⟨cx,⟨no,s⟩|⟨pass,cy,t,minimal⟩⟩
  · exact ⟨cx,.inl ⟨fun p => no ((same x cx).mpr p),s⟩⟩
  exact ⟨cx,.inr ⟨(same x cx).mp pass,cy,(same y cy).mp t,
    fun z cz p => minimal z cz ((same z cz).mpr p)⟩⟩

/-- Even all four entries x,y,a,b together carry exactly the finite
    response profile, including the unsuccessful prefix. -/
theorem sr_motion_profile (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) (hs : Supported φ) (hc : formulaRegisters φ = [])
    (gs : Supported ψ) (gc : formulaRegisters ψ = []) :
    (∀ x y a b, sr_motion Q e o K L φ d x y a b ↔ sr_motion Q e o K L ψ d x y a b) ↔
      ∀ n, scThreshold (fun _ => 0) φ n = scThreshold (fun _ => 0) ψ n := by
  constructor
  · intro same n
    obtain ⟨x,v⟩ := rnum_total w n
    obtain ⟨⟨y,a,b,m⟩,left⟩ := sr_motion_read w read pin pd hs hc v
    have right := (sr_motion_read w read pin pd gs gc v).2 y a b ((same x y a b).mp m)
    exact scCut_bool ((left y a b m).2.2.2.symm.trans right.2.2.2)
  intro tests x y a b
  obtain ⟨k,l⟩ := (tl_formula w).mp read
  obtain ⟨u,t⟩ := sr_faces w k l
  have eq {S : X → X → Prop} (g : sr_agree S Q) (z : X) (c : rc_count S e o z) :
      sr_limited S e o φ z ↔ sr_limited S e o ψ z := by
    obtain ⟨n,v⟩ := rnum_cover ((sr_count g e o z).mp c)
    apply (sr_limited_meaning w g hs hc v).trans
    rw [tests]
    exact (sr_limited_meaning w g gs gc v).symm
  exact ⟨fun m => ⟨sr_step_transfer (eq u) m.1,sr_step_transfer (eq t) m.2.1,m.2.2⟩,
    fun m => ⟨sr_step_transfer (fun z c => (eq u z c).symm) m.1,
      sr_step_transfer (fun z c => (eq t z c).symm) m.2.1,m.2.2⟩⟩

#print axioms sr_motion
#print axioms sr_motion_at
#print axioms sr_motion_read
#print axioms sr_motion_trace
#print axioms sr_step_transfer
#print axioms sr_motion_profile
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
