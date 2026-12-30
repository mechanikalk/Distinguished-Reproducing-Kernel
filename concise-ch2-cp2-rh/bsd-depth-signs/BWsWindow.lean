import BWsRestrict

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

/-- One prime reads every pair whose clearing and squared cleared
    error lie in the prefix avoided by the prime. -/
theorem bws_probe (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p)
    (miss : ∀ j, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j b →
      ¬ CountDvd Q e o p j) :
    ∀ x y z d u r, ZRational Q e o x → ZRational Q e o y →
        BUError Q e o A B x y z → rc_count Q e o d → ¬ SameRow Q d o →
        Whole Q e o u → am_mul Q e o d z u → am_mul Q e o u u r →
        Within Q e o d b → Within Q e o r b →
        (BUProbe Q e o A B p x y ↔ BUPoint Q e o A B x y) := by
  intro x y z d u r hx hy err hd nd hu dz uu db rb
  constructor
  · intro hit
    rcases hs_row_cases w z o with zo|nz
    · obtain ⟨i,j,k,a,v,cube,ax,ij,kB,yy,vz⟩ := err
      exact ⟨hx,hy,i,j,k,a,v,cube,ax,ij,kB,yy,(ag_rows w am_refl zo am_refl).mp vz⟩
    have nu := aq_live w dz nd nz
    have pr := hit z d u r err hd (miss d hd nd db) hu dz uu
    exact (miss r (whole_square w hu uu) (aq_live w uu nu nu) rb pr).elim
  intro pt z' d' u' r' err' _ _ _ dz' uu'
  have zo := bu_error_unique w err' pt.2.2 am_refl am_refl
  exact cd_zero w hp.1 ((am_zero w uu').mpr (.inl ((am_zero w dz').mpr (.inr zo))))

/-- Choose one exclusion before any candidate pair. Every prime
    contributing to the remaining charge tests all the indicated pairs.
    The same charge still forces the earlier layers together. -/
theorem bws_window (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hb : rc_count Q e o b) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
      (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
        ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ (∀ x y z d u r, ZRational Q e o x → ZRational Q e o y →
          BUError Q e o A B x y z → rc_count Q e o d → ¬ SameRow Q d o →
          Whole Q e o u → am_mul Q e o d z u → am_mul Q e o u u r →
          Within Q e o d b → Within Q e o r b →
          (BUProbe Q e o A B p x y ↔ BUPoint Q e o A B x y))) ∧
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)) ∧
      BWsTogether Q e o (BUCoeff Q e o A B h) i G s := by
  obtain ⟨c,hc,nc,all⟩ := count_common_multiple w hb
  obtain ⟨s,hs,ns,ok,mass,together⟩ :=
    bws_restrict w hA hB mask nh path thin (bv_keep hc nc) ht nt
  refine ⟨s,hs,ns,?_,mass,together⟩
  intro p hp miss
  obtain ⟨pt,ph,pc⟩ := ok p hp miss
  exact ⟨pt,ph,bws_probe w hp (fun j hj nj jb pj => pc (cd_trans w pj (all j hj nj jb)))⟩

#print axioms bws_probe
#print axioms bws_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
