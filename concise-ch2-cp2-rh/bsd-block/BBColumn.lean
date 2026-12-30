import BBKeep
import BBNext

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

/-- The value at a retained power is fixed by the very same grid used by the column. -/
theorem bb_value (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h) (grid : BUCount Q e o A B p N)
    (pow : rpow_at Q e o p k d) (pd : am_mul Q e o p d b)
    (got : BLWeight Q e o (BUCoeff Q e o A B h) b x) :
    rc_count Q e o x ∧ BBValue Q e o p N d x := by
  obtain ⟨r,hr,val,block⟩ := bb_kept w hA hB hh hp keep grid pow pd
  have hd := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have rx := am_rev (bb_unit w hp (count_mul w hp.1 hd pd) (bl_weight_one w) block got)
  refine ⟨count_move w hr rx,?_⟩
  rcases val with ⟨de,re⟩|⟨div,dN⟩
  · exact .inl ⟨de,(ag_rows w rx am_refl am_refl).mp re⟩
  exact .inr ⟨div,am_move w dN am_refl am_refl rx⟩

/-- Every divisor pass preserves factorization across a whole prime power. -/
theorem bb_factor (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BBFactors Q e o (BLWeight Q e o G) := by
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  refine (path (fun _ H => BOData Q e o H ∧ H e e ∧ BBFactors Q e o (BLWeight Q e o H))
    (fun _ _ => ⟨data,unit,?_⟩)
    (fun _ _ _ old _ => ⟨bo_repeat_data w old.1,bo_initial w (cd_self w (count_one w)) old.2.1,
      bb_next w old.1 old.2.1 old.2.2⟩)).2.2
  intro p k d m n x y z hp pow hm pm dm dx my nz
  have hd := (tally_input w ((multiplicity_power w hp pow p).1 am_refl)).1
  have out := bl_data w data
  obtain ⟨r,block⟩ : ∃ r, BBBlock Q e o p d r (BLWeight Q e o (BUCoeff Q e o A B h)) := by
    rcases cd_decide w hp.1 hh with div|keep
    · exact ⟨d,bb_omitted w law hp div pow⟩
    rcases rpow_cases pow with ⟨_,de⟩|⟨i,u,prev,_,pu⟩
    · refine ⟨e,?_⟩
      intro a b s t ha pa dab as' bt
      have ab := am_congr w am_one_left dab (am_rev de) am_refl
      exact am_move w am_one_left am_refl am_refl
        (out.2.2 a b s t ha (fun ao => pa (cd_zero w hp.1 ao)) ab as' bt)
    obtain ⟨N,grid,_⟩ := bu_count w hA hB hp
    obtain ⟨v,_,_,col⟩ := bb_kept w hA hB hh hp keep grid prev pu
    exact ⟨v,col⟩
  have xr := bb_unit w hp hd (bl_weight_one w) block dx
  exact am_move w (block m n y z hm pm dm my nz) (am_rev xr) am_refl am_refl

#print axioms bb_value
#print axioms bb_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
