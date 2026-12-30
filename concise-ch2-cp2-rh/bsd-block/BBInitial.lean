import BBColumn
import BBBound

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bb_ceiling (w : rw_marked Q e o f M D P)
    (val : BBValue Q e o p N d x) (dN : am_mul Q e o d N y) :
    Within Q e o x y := by
  rcases val with ⟨de,xe⟩|⟨_,dx⟩
  · exact ⟨e,count_one w,(ag_rows w am_refl am_refl
      (am_congr w am_one_left dN (am_rev de) am_refl)).mp xe⟩
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w dx dN am_refl am_refl)⟩

/-- The two ordinates per abscissa and the single point at infinity give N ≤ 3p. -/
theorem bb_grid (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hp : CountPrime Q e o p) (grid : BUCount Q e o A B p N)
    (two : IntrinsicSum Q e e a) (three : IntrinsicSum Q a e c)
    (cp : am_mul Q e o c p t) : Within Q e o N t := by
  obtain ⟨m,b,s,pp,read,be⟩ := bv_first grid
  obtain ⟨u,pu⟩ := (an_group w).reversible.toProbeSum.total p p
  have sum := ad_right w (an_group w) three ((ri_double w two).mpr pu) am_one_left cp
  obtain ⟨i,hi,bi⟩ := bl_bound w hA hB hp pp read pu
  obtain ⟨j,hj,ej⟩ := be_pos w hp.1 hp.2.1
  obtain ⟨l,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  exact ⟨l,count_add w hi hj ij,bp_grid w bi ej sum be ij⟩

theorem bb_initial (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h) :
    ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ BBLocal Q e o c (BUCoeff Q e o A B h) := by
  obtain ⟨a,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,three⟩ := (an_group w).reversible.toProbeSum.total a e
  have ha := rc_succ (count_one w) two
  have hc := rc_succ ha three
  have nc : ¬ SameRow Q c o := fun co => am_one_live w
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w (count_one w))
      ((ag_rows w am_refl am_refl co).mp three)).2
  have law := bu_law w hA hB hh
  refine ⟨c,hc,nc,?_⟩
  intro p k d x r hp pow dx cr
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have dr := divisor_within w hd (aq_live w cr nc nd) ⟨c,hc,aq_comm w cr (cd_axis w hd)⟩
  rcases cd_decide w hp.1 hh with div|keep
  · exact ⟨d,hd,dr,.inl (bb_unit w hp hd (bl_weight_one w) (bb_omitted w law hp div pow) dx)⟩
  rcases rpow_cases pow with ⟨_,de⟩|⟨i,u,prev,_,pu⟩
  · have xe := (bl_data w (bu_data w law)).2.2 d e x e hd nd de dx (bl_weight_one w)
    exact ⟨d,hd,dr,.inl (am_trans xe (am_rev de))⟩
  have hu := (tally_input w ((multiplicity_power w hp prev p).1 am_refl)).1
  obtain ⟨N,grid,hN,_⟩ := bu_count w hA hB hp
  obtain ⟨hx,val⟩ := bb_value w hA hB hh hp keep grid prev pu dx
  obtain ⟨y,_,uN⟩ := cd_mul w hu hN
  obtain ⟨t,_,cp⟩ := cd_mul w hc hp.1
  have ur := packet_commute w cp (aq_comm w pu (cd_axis w hu)) cr
  exact ⟨x,hx,within_trans w (bb_ceiling w val uN)
    (be_mono w hu (bb_grid w hA hB hp grid two three cp) uN ur),.inl am_refl⟩

#print axioms bb_ceiling
#print axioms bb_grid
#print axioms bb_initial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
