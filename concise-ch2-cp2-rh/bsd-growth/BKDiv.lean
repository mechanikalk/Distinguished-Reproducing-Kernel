import BKDivCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F : X → X → Prop}
variable {e o f n u v x : X}

/-- Fix the divisor. Its cofactor occurs once within the rectangle
    whenever the divisor test succeeds. -/
theorem bk_div_row (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (nn : ¬ SameRow Q n o) (hx : rc_count Q e o x) (nx : Within Q e o n x)
    (first : BODiv Q e o F n u) :
    BOScan Q e o (fun d t => BOScan Q e o (BKDivCell Q e o F n d) o x t) o n u := by
  refine first (fun b s =>
    BOScan Q e o (fun d t => BOScan Q e o (BKDivCell Q e o F n d) o x t) o b s)
    (fun _ _ => bo_start) ?_
  intro i d r s hi prev id' step
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨t,scan⟩ := bo_exists w ((bk_div_cells w data n).1 d hd nd) (rc_null am_refl) hx
  refine bo_next hi prev id' (.inl ⟨cd_zero w hd am_refl,t,scan,?_⟩)
  rcases step with ⟨⟨m,hm,dm⟩,v,dv,rv⟩|⟨miss,rs⟩
  · have nm := fun mo => nn ((am_zero w dm).mpr (.inr mo))
    have mn := divisor_within w hm nn ⟨d,hd,aq_comm w dm (cd_axis w hm)⟩
    have vt : SameRow Q v t := by
      refine bk_div_spot w hm nm (within_trans w mn nx) ?_ scan
      rintro b z _ _ (⟨db,dz⟩|⟨no,zo⟩)
      · exact ⟨fun _ => data.2.2 d d v z hd nd am_refl dv dz,
          fun ne => (ne ((am_cancel w nd dm db).mpr am_refl)).elim⟩
      exact ⟨fun mb => (no (am_move w dm am_refl mb am_refl)).elim,fun _ => zo⟩
    exact (ag_rows w am_refl vt am_refl).mp rv
  have blank : SameRow Q t o := by
    refine bk_zero w ?_ scan
    rintro b z hb _ (⟨db,_⟩|⟨_,zo⟩)
    · exact (miss ⟨b,hb,db⟩).elim
    exact zo
  exact (rc_add_zero w blank).mpr rs

/-- Fix the spacing. Scanning the possible factors gives the
    reading at the quotient, with a blank when division fails. -/
theorem bk_div_column (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (nn : ¬ SameRow Q n o) :
    BOAgree Q e o (fun m t => BOScan Q e o (fun d z => BKDivCell Q e o F n d m z) o n t)
      (fun m t => BKStride Q e o F m n t) := by
  rintro m u v hm nm scan (⟨d,hd,md,dv⟩|⟨miss,vo⟩)
  · have nd := fun do' => nn ((am_zero w md).mpr (.inr do'))
    have dm := aq_comm w md (cd_axis w hd)
    have dn := divisor_within w hd nn ⟨m,hm,dm⟩
    refine am_rev (bk_div_spot w hd nd dn ?_ scan)
    rintro a t _ _ (⟨prod,at'⟩|⟨no,to'⟩)
    · have da := (am_cancel w nm md (aq_comm w prod (cd_axis w hm))).mpr am_refl
      exact ⟨fun eq => data.2.2 d a v t hd nd eq dv at',fun ne => (ne da).elim⟩
    exact ⟨fun eq => (no (am_move w dm eq am_refl am_refl)).elim,fun _ => to'⟩
  refine am_trans (bk_zero w ?_ scan) (am_rev vo)
  rintro a t ha _ (⟨prod,_⟩|⟨_,to'⟩)
  · exact (miss ⟨a,ha,aq_comm w prod (cd_axis w hm)⟩).elim
  exact to'

/-- The divisor pass at n is the sum of the spaced readings at n
    through any endpoint at least n. -/
theorem bk_div (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hx : rc_count Q e o x) (nx : Within Q e o n x)
    (first : BODiv Q e o F n u)
    (second : BOScan Q e o (fun m v => BKStride Q e o F m n v) o x v) :
    SameRow Q u v := by
  obtain ⟨rows,cols⟩ := bk_div_cells w data n
  have sums := bk_scan_data (R':=fun m d z => BKDivCell Q e o F n d m z) w cols rows hn
  obtain ⟨r,right⟩ := bo_exists w sums (rc_null am_refl) hx
  have ur := bk_swap (R':=BKDivCell Q e o F n) w rows cols hn hx
    (bk_div_row w data nn hx nx first) right
  exact am_trans ur (bo_forward w (bk_column w data hn nn) (bk_div_column w data nn)
    right second)

#print axioms bk_div_row
#print axioms bk_div_column
#print axioms bk_div
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
