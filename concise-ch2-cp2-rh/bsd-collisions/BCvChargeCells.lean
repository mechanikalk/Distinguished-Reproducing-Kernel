import BCvMultipleCases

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

/-- A pair in the table supplies a hit for every name of its grid index. -/
theorem bcv_charge_cell (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (table : BCvTable Q e o p m C R)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (hit : R x y) :
    ∃ i, BQCell Q e o p i x y ∧ rc_count Q e o i ∧ ¬ SameRow Q i o ∧
      Within Q e o i m ∧ ∀ j, SameRow Q i j → C j := by
  obtain ⟨i,hi,ni,im,cell,_⟩ := (bq_grid w hp.1 hp.2.1 sq).2 x y hx hy xp yp
  refine ⟨i,cell,hi,ni,im,?_⟩
  intro j ij
  obtain ⟨l,le,div⟩ := cell
  obtain ⟨d,hd,id'⟩ := im
  have jm : Within Q e o j m := ⟨d,hd,(ag_rows w ij am_refl am_refl).mp id'⟩
  exact (table j x y (count_move w hi ij) (fun jo => ni (am_trans ij jo)) jm
    ⟨l,(ag_rows w am_refl am_refl ij).mp le,div⟩).mpr hit

/-- A single named hit contributes at least one to the count, leaving
    a scan that retains every other hit. -/
theorem bcv_charge_one (w : rw_marked Q e o f M D P)
    (scan : CountRead Q e o C m c k)
    (hx : rc_count Q e o x ∧ ¬ SameRow Q x o ∧ Within Q e o x m ∧
      ∀ i, SameRow Q x i → C i) :
    ∃ a b j, Within Q e o e a ∧ CountRead Q e o (fun i => C i ∧ ¬ SameRow Q x i) m b j ∧
      IntrinsicSum Q a b c := by
  obtain ⟨a,_,b,j,yes,no,ab⟩ := bqp_partition (U:=fun i => SameRow Q x i)
    w (fun i _ => hs_row_cases w x i) scan
  have na := bcv_live w yes hx.1 hx.2.1 hx.2.2.1 (fun i xi => ⟨hx.2.2.2 i xi,xi⟩)
  exact ⟨a,b,j,be_pos w (count_read_counts w yes).2.1 na,no,ab⟩

/-- Set aside three distinct hits, with a scan of all the others. -/
theorem bcv_charge_three (w : rw_marked Q e o f M D P)
    (scan : CountRead Q e o C m c k)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (hx : rc_count Q e o x ∧ ¬ SameRow Q x o ∧ Within Q e o x m ∧ ∀ i, SameRow Q x i → C i)
    (hy : rc_count Q e o y ∧ ¬ SameRow Q y o ∧ Within Q e o y m ∧ ∀ i, SameRow Q y i → C i)
    (hz : rc_count Q e o z ∧ ¬ SameRow Q z o ∧ Within Q e o z m ∧ ∀ i, SameRow Q z i → C i)
    (xy : ¬ SameRow Q x y) (xz : ¬ SameRow Q x z) (yz : ¬ SameRow Q y z) :
    ∃ a b j, Within Q e o v a ∧
      CountRead Q e o (fun i => ((C i ∧ ¬ SameRow Q x i) ∧ ¬ SameRow Q y i) ∧
        ¬ SameRow Q z i) m b j ∧ IntrinsicSum Q a b c := by
  obtain ⟨a,_,_,ea,one,ab⟩ := bcv_charge_one w scan hx
  obtain ⟨b,_,_,eb,rest,bc⟩ := bcv_charge_one (x:=y) w one
    ⟨hy.1,hy.2.1,hy.2.2.1,fun i yi => ⟨hy.2.2.2 i yi,fun xi => xy (am_trans xi (am_rev yi))⟩⟩
  obtain ⟨d,r,j,ed,last,dr⟩ := bcv_charge_one (x:=z) w rest
    ⟨hz.1,hz.2.1,hz.2.2.1,fun i zi =>
      ⟨⟨hz.2.2.2 i zi,fun xi => xz (am_trans xi (am_rev zi))⟩,
       fun yi => yz (am_trans yi (am_rev zi))⟩⟩
  obtain ⟨l,al⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨n,ln⟩ := (an_group w).reversible.toProbeSum.total l d
  have ul := bds_harmonic_add w ea eb two al
  exact ⟨n,r,j,bds_harmonic_add w ul ed three ln,last,
    defect_assoc w ln dr (defect_assoc w al bc ab)⟩

#print axioms bcv_charge_cell
#print axioms bcv_charge_one
#print axioms bcv_charge_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
