import BKSwap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f a b d m n u v x : X}

/-- In the rectangle of factor pairs, retain the reading at the
    first factor exactly where the product is the prescribed row. -/
def BKDivCell (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n d m v : X) : Prop :=
  (am_mul Q e o d m n ∧ F d v) ∨ (¬ am_mul Q e o d m n ∧ SameRow Q v o)

theorem bk_div_cells (w : rw_marked Q e o f M D P) (data : BOData Q e o F) (n : X) :
    (∀ d, rc_count Q e o d → ¬ SameRow Q d o → BOData Q e o (BKDivCell Q e o F n d)) ∧
    (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      BOData Q e o (fun d v => BKDivCell Q e o F n d m v)) := by
  have existsAt (d m : X) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
      ∃ v, BKDivCell Q e o F n d m v := by
    obtain ⟨z,dm,_⟩ := am_total w (cd_axis w hd) m
    rcases hs_row_cases w z n with zn|ne
    · obtain ⟨v,dv⟩ := data.1 d hd nd
      exact ⟨v,.inl ⟨am_move w dm am_refl am_refl zn,dv⟩⟩
    exact ⟨o,.inr ⟨fun hit => ne (am_congr w dm hit am_refl am_refl),am_refl⟩⟩
  have signed {d m v : X} (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
      (cell : BKDivCell Q e o F n d m v) : Whole Q e o v := by
    rcases cell with ⟨_,dv⟩|⟨_,vo⟩
    · exact data.2.1 d v hd nd dv
    exact .inl (rc_null vo)
  have same {d m a b u v : X} (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
      (da : SameRow Q d a) (mb : SameRow Q m b)
      (left : BKDivCell Q e o F n d m u) (right : BKDivCell Q e o F n a b v) :
      SameRow Q u v := by
    rcases left with ⟨dm,du⟩|⟨no,uo⟩
    · rcases right with ⟨ab,av⟩|⟨miss,vo⟩
      · exact data.2.2 d a u v hd nd da du av
      exact (miss (am_move w dm da mb am_refl)).elim
    rcases right with ⟨ab,av⟩|⟨miss,vo⟩
    · exact (no (am_move w ab (am_rev da) (am_rev mb) am_refl)).elim
    exact am_trans uo (am_rev vo)
  exact ⟨fun d hd nd => ⟨fun m _ _ => existsAt d m hd nd,
      fun _ _ _ _ => signed hd nd,fun _ _ _ _ _ _ => same hd nd am_refl⟩,
    fun m _ _ => ⟨fun d => existsAt d m,fun _ _ => signed,
      fun _ _ _ _ hd nd da => same hd nd da am_refl⟩⟩

/-- A running sum with just one possible contribution reads that
    contribution at all endpoints containing its index. -/
theorem bk_div_spot (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ax : Within Q e o a x)
    (spot : ∀ b t, rc_count Q e o b → ¬ SameRow Q b o → F b t →
      (SameRow Q a b → SameRow Q u t) ∧ (¬ SameRow Q a b → SameRow Q t o))
    (scan : BOScan Q e o F o x v) : SameRow Q u v := by
  refine (scan (fun b t => (Within Q e o a b → SameRow Q u t) ∧
    (Smaller Q e o b a → SameRow Q t o)) ?_ ?_).1 ax
  · intro b t bo to'
    refine ⟨?_,fun _ => to'⟩
    rintro ⟨d,hd,ad⟩
    exact (na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl bo).mp ad)).1).elim
  intro i b r t hi ih ib step
  have hb := rc_succ hi ib
  obtain ⟨_,s,bs,rs⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  have cell := spot b s hb (roc_live w hi ib) bs
  have still := fun ne => (rc_add_zero w (cell.2 ne)).mp rs
  constructor
  · intro ab
    rcases hs_row_cases w a b with eq|ne
    · have ia : Smaller Q e o i a := ⟨e,count_one w,am_one_live w,
        (ag_rows w am_refl am_refl (am_rev eq)).mp ib⟩
      exact am_trans (cell.1 eq) ((rc_add_zero w (ih.2 ia)).mp (an_swap w rs))
    exact am_trans (ih.1 (bqh_back w ib ab ne)) (still ne)
  intro ba
  have ne : ¬ SameRow Q a b := fun eq => read_no_back w ba
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
  exact am_trans (am_rev (still ne)) (ih.2 (read_smaller_back w ib ba))

#print axioms BKDivCell
#print axioms bk_div_cells
#print axioms bk_div_spot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
