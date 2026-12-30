import BUProbe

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- A failed exact comparison has a detecting prime even after
    excluding any given nonzero count of factors. Use the same
    nontrivial cubic return as the rotation calculation. -/
theorem bu_detect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hx : ZRational Q e o x) (hy : ZRational Q e o y) :
    BUPoint Q e o A B x y ↔
      ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h → BTSpin Q e o p a →
        BUProbe Q e o A B p x y := by
  constructor
  · intro pt p a hp _ _ z d u r err _ _ _ dz uu
    have zo := bu_error_unique w err pt.2.2 am_refl am_refl
    exact cd_zero w hp.1 ((am_zero w uu).mpr (.inl ((am_zero w dz).mpr (.inr zo))))
  intro all
  obtain ⟨z,err,d,u,hd,nd,hu,dz⟩ := bu_clear w hA hB hx hy
  rcases hs_row_cases w z o with zo|nz
  · obtain ⟨r,s,t,b,v,cube,ax,rs,tb,yy,vz⟩ := err
    exact ⟨hx,hy,r,s,t,b,v,cube,ax,rs,tb,yy,(ag_rows w am_refl zo am_refl).mp vz⟩
  obtain ⟨r,uu,_⟩ := am_total w (am_star_axis w (whole_real w hu)) u
  have hr := whole_square w hu uu
  have nu := aq_live w dz nd nz
  obtain ⟨l,hl,dl⟩ := cd_mul w hd hr
  obtain ⟨b,hb,hb'⟩ := cd_mul w hh hl
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  obtain ⟨q,en⟩ := plus e n
  obtain ⟨p,a,hp,_,_,miss,_,spin⟩ := bt_supply w two en hb
    (aq_live w hb' nh (aq_live w dl nd (aq_live w uu nu nu)))
  have ph : ¬ CountDvd Q e o p h := fun div => miss (cd_trans w div ⟨l,hl,hb'⟩)
  have pl : ¬ CountDvd Q e o p l := fun div =>
    miss (cd_trans w div ⟨h,hh,aq_comm w hb' (cd_axis w hl)⟩)
  have pd : ¬ CountDvd Q e o p d := fun div => pl (cd_trans w div ⟨r,hr,dl⟩)
  have pr := all p a hp ph spin z d u r err hd pd hu dz uu
  exact (pl (cd_trans w pr ⟨d,hd,aq_comm w dl (cd_axis w hr)⟩)).elim

/-- At individual positions the local and global questions agree,
    before replacing the set of hits by its size. -/
def BUComparison (Q : X → X → Prop) (e o A B : X) : Prop :=
  (∀ p t x y, CountPrime Q e o p → BQCell Q e o p t x y →
    (BUHit Q e o A B p t ↔ BUProbe Q e o A B p x y)) ∧
  ∀ h x y, rc_count Q e o h → ¬ SameRow Q h o → ZRational Q e o x → ZRational Q e o y →
    (BUPoint Q e o A B x y ↔
      ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p h → BTSpin Q e o p a →
        BUProbe Q e o A B p x y)

theorem bu_comparison (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) : BUComparison Q e o A B :=
  ⟨fun _ _ _ _ => bu_cell w hA hB,fun _ _ _ => bu_detect w hA hB⟩

#print axioms bu_detect
#print axioms BUComparison
#print axioms bu_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
