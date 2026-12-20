import ThermalBlankStage
import ThermalMeanOrderPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- At a positive count the reciprocal of the single-blank quadrance
    is itself a count. Read the three cases by multiplication. -/
theorem thermal_blank_count (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) (cell : RadialCell Q e o h q r)
    {V' : X → Prop} (nz : ¬ SameRow Q n o)
    (run : RetentionAfter Q e o K L (SameRow Q o) n V') :
    ∃ m a b, rc_count Q e o m ∧ RadialLe Q e o n m ∧
      IntrinsicSum Q m e a ∧ am_mul Q e o a q b ∧
      ((¬ ∃ z, BlankOn Q e o L V' q z) ↔ ro_less Q e o b e) ∧
      (SingleBlank Q e o L V' q ↔ SameRow Q b e) ∧
      (SplitBlank Q e o L V' q ↔ ro_less Q e o e b) := by
  obtain ⟨_,m,_,p,x,t,cm,_,peak,mp,_,first,_,one,all⟩ :=
    thermal_blank_stage w ee k' l' two nz run
  obtain ⟨_,_,le⟩ := thermal_retained_count w k' l' nz run peak
  obtain ⟨_,_,_,ep,xt,_⟩ := thermal_cell_read w first
  obtain ⟨a,me⟩ := (an_group w).reversible.toProbeSum.total m e
  obtain ⟨u,mx,_⟩ := am_total w (ad_axis w mp) x
  have mu := ag_distrib w ep (am_one_right w (ad_axis w mp)) mp mx
  have at' := am_compose w (am_move w mx am_refl am_refl ((an_group w).single mu me)) xt mp
  have pa := ro_rise w (roc_nonnegative w cm) (ro_unit w) me
  obtain ⟨b,aq,_⟩ := am_total w (ad_axis w at') q
  obtain ⟨none,many⟩ := all _ _ _ cell
  exact ⟨m,a,b,cm,le,me,aq,none.trans (ro_dilate w pa aq at'),
    (one q).trans (am_cancel w pa.2 aq at'),many.trans (ro_dilate w pa at' aq)⟩

/-- Detection at count n forces at least two rows at that very
    evaluation and at every evaluation with a larger count. -/
theorem thermal_count_split (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) (cell : RadialCell Q e o h q r)
    (cn : rc_count Q e o n) (nq : am_mul Q e o n q j) (ej : ro_less Q e o e j)
    {V' : X → Prop} (ni : RadialLe Q e o n i)
    (run : RetentionAfter Q e o K L (SameRow Q o) i V') :
    SplitBlank Q e o L V' q := by
  have pq := (thermal_cell_read w cell).2.1
  have live : ¬ SameRow Q n o := fun no =>
    ro_strict w (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ej)
      (am_rev ((am_zero w nq).mpr (.inl no)))
  have pn : ro_positive Q e o n := ⟨roc_nonnegative w cn,live⟩
  have iz := ((ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp pn) ni)).2
  obtain ⟨_,_,_,_,im,me,aq,_,_,many⟩ := thermal_blank_count w ee k' l' two cell iz run
  have na := thermal_weak (thermal_le_lt w (thermal_le_trans w ni im) (roc_next w me))
  have rq := am_star_axis w (ro_self w pq)
  exact many.mpr (thermal_strict_weak w ej
    (thermal_le_scale w pq na (aq_comm w nq rq) (aq_comm w aq rq)))

#print axioms thermal_blank_count
#print axioms thermal_count_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
