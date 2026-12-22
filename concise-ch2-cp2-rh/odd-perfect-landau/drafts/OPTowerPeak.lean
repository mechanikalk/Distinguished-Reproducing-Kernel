import OPTowerCap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A positive power of q dividing C with divisor reading r^x. -/
def OPTowerPiece (Q : X → X → Prop) (e o r C q x : X) : Prop :=
  ∃ j y i b, rpow_at Q e o q j y ∧ (¬ SameRow Q j o) ∧ CountDvd Q e o y C ∧
    DivisorRead Q e o y i b ∧ rpow_at Q e o r x b

/-- The full power at q attains the largest exponent among all
    contributing powers with the same prime row. -/
theorem op_tower_source {C : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r v a)
    (read : DivisorRead Q e o C c a) (hq : CountPrime Q e o q) (qc : CountDvd Q e o q C) :
    ∃ x, rc_count Q e o x ∧ OPTowerPiece Q e o r C q x ∧
      ∀ p z, SameRow Q p q → OPTowerPiece Q e o r C p z → Within Q e o z x := by
  obtain ⟨j,y,s,i,b,h,u,tall,qy,ys,_,scan,base,_,bu⟩ := op_split_read w hq read
  obtain ⟨hs,_,hu⟩ := count_read_counts w base.2
  obtain ⟨x,rx⟩ := op_local_factor w hr pow (count_read_counts w scan.2).2.2 ⟨u,hu,bu⟩
  refine ⟨x,rpow_count rx,⟨j,y,i,b,qy,(multiplicity_support w hq tall).mp qc,
    ⟨s,hs,ys⟩,scan,rx⟩,?_⟩
  rintro p z pq ⟨k,t,l,g,pt,_,tc,short,rz⟩
  have qt := rpow_move w pt pq am_refl am_refl
  have kj := (multiplicity_power_test w hq tall qt).mp tc
  have gb := op_fort_compare w hq qt qy short scan (op_cap_envelope_exp w hq.1 hq.2.1 qt qy kj)
  obtain ⟨d,hd,de⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have er : Smaller Q e o e r := ⟨d,hd,fun do' =>
    hr.2.2.1 (am_rev ((rc_add_zero w do').mp (an_swap w de))),an_swap w de⟩
  exact (op_bound w (rpow_count rz) (rpow_count rx)).resolve_right fun xz =>
    read_no_back w (op_pow_rise w hr.1 er rx rz xz) gb

/-- A positive total exponent forces a contributing prime row
    whose exponent times the row count bound covers the total. -/
theorem op_tower_peak {C : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r v a)
    (read : DivisorRead Q e o C c a) (few : OPFew Q e o C m) (nv : ¬ SameRow Q v o) :
    ∃ q j y i b x t, CountPrime Q e o q ∧ rpow_at Q e o q j y ∧ (¬ SameRow Q j o) ∧
      CountDvd Q e o y C ∧ DivisorRead Q e o y i b ∧ rpow_at Q e o r x b ∧
      am_mul Q e o m x t ∧ Within Q e o v t := by
  let A := fun q => CountPrime Q e o q ∧ CountDvd Q e o q C
  let Peak := fun (S : X → Prop) => ∃ x, rc_count Q e o x ∧
    (SameRow Q x o ∨ ∃ q, A q ∧ OPTowerPiece Q e o r C q x) ∧
    ∀ p z, S p → OPTowerPiece Q e o r C p z → Within Q e o z x
  obtain ⟨i,y,prod⟩ := op_tail_rows w read
  have top : Peak A := by
    refine prod (fun S _ _ => (∀ q, S q → A q) → Peak S) ?_ ?_ (fun _ h => h)
    · exact fun _ _ _ empty _ _ _ =>
        ⟨o,rc_null am_refl,.inl am_refl,fun p _ hit _ => (empty p hit).elim⟩
    intro U S q _ _ _ _ uq _ drop ih _ _ keep
    obtain ⟨x,hx,source,old⟩ := ih (fun p sp => keep p ((drop p).mp sp).1)
    obtain ⟨u,hu,part,best⟩ := op_tower_source w hr pow read (keep q uq).1 (keep q uq).2
    rcases op_bound w hu hx with ux|xu
    · refine ⟨x,hx,source,?_⟩
      intro p z up piece
      rcases hs_row_cases w p q with pq|diff
      · exact within_trans w (best p z pq piece) ux
      exact old p z ((drop p).mpr ⟨up,diff⟩) piece
    refine ⟨u,hu,.inr ⟨q,keep q uq,part⟩,?_⟩
    intro p z up piece
    rcases hs_row_cases w p q with pq|diff
    · exact best p z pq piece
    obtain ⟨g,hg,_,xg⟩ := xu
    exact within_trans w (old p z ((drop p).mpr ⟨up,diff⟩) piece) ⟨g,hg,xg⟩
  obtain ⟨x,hx,source,all⟩ := top
  obtain ⟨t,_,mx⟩ := cd_mul w few.1 hx
  have vt := op_tower_cap w hr pow read few hx mx (by
    intro q j y h b z hq qy nj yc scan rz
    have qd := (multiplicity_support w hq ((multiplicity_power w hq qy q).1 am_refl)).mpr nj
    exact all q z ⟨hq,cd_trans w qd yc⟩ ⟨j,y,h,b,qy,nj,yc,scan,rz⟩)
  rcases source with xo|⟨q,⟨hq,_⟩,j,y,h,b,qy,nj,yc,scan,rx⟩
  · obtain ⟨g,hg,vg⟩ := vt
    have to' := (am_zero w mx).mpr (.inr xo)
    exact (nv (ro_proper w (roc_nonnegative w (rpow_count pow)) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl to').mp vg)).1).elim
  exact ⟨q,j,y,h,b,x,t,hq,qy,nj,yc,scan,rx,mx,vt⟩

#print axioms OPTowerPiece
#print axioms op_tower_source
#print axioms op_tower_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
