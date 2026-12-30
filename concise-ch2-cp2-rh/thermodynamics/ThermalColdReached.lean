import ThermalBlankCount
import ThermalReachedRows
import ThermalColdCount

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

/-- Any observed blank yields a count that detects the quadrance.
    An equality at the first observation is handled by doubling. -/
theorem thermal_reached_count (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) (cell : RadialCell Q e o h q r)
    (hit : ∃ z, BlankOn Q e o L (ReachedRows Q e o K L) q z) :
    ∃ n b, rc_count Q e o n ∧ am_mul Q e o n q b ∧ ro_less Q e o e b := by
  obtain ⟨z,read,y,⟨i,V',run,vy⟩,blank⟩ := hit
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have next := thermal_retention_step run ij
  obtain ⟨_,a,b,cm,_,me,aq,none,_⟩ := thermal_blank_count w ee k' l' two cell
    (roc_live w (thermal_retention_count run) ij) next
  have ca := rc_succ cm me
  have pb := ro_product w (roc_nonnegative w ca) (thermal_cell_read w cell).2.1 aq
  rcases ro_total w (ro_self w pb) (ro_self w (ro_unit w).1) with eq|lt|gt
  · obtain ⟨n,aa⟩ := (an_group w).reversible.toProbeSum.total a a
    have cn := count_add w ca ca aa
    obtain ⟨c,nq,_⟩ := am_total w (am_star_axis w (rc_self w cn)) q
    have bb := ad_right w (an_group w) aa aq aq nq
    exact ⟨n,c,cn,nq,roc_next w ((ag_rows w eq eq am_refl).mp bb)⟩
  · exact False.elim (none.mpr lt ⟨z,read,y,.inl vy,blank⟩)
  exact ⟨a,b,ca,aq,gt⟩

theorem thermal_split_reached {V' : X → Prop}
    (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (split : SplitBlank Q e o L V' q) :
    SplitBlank Q e o L (ReachedRows Q e o K L) q := by
  obtain ⟨x,y,⟨rx,i,vi,ix⟩,⟨ry,j,vj,jy⟩,ne⟩ := split
  exact ⟨x,y,⟨rx,i,⟨n,V',run,vi⟩,ix⟩,⟨ry,j,⟨n,V',run,vj⟩,jy⟩,ne⟩

/-- The count gain test, contact with the reached collection at
    this quadrance, and eventual splitting are equivalent. -/
theorem thermal_cold_reached (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) (read : hs_read Q e o true e x e o q v) :
    (ColdVanishes Q e o K x ↔ ∃ n b, rc_count Q e o n ∧
      am_mul Q e o n q b ∧ ro_less Q e o e b) ∧
    (ColdVanishes Q e o K x ↔ ∃ z, BlankOn Q e o L (ReachedRows Q e o K L) q z) ∧
    (ColdVanishes Q e o K x ↔ SplitBlank Q e o L (ReachedRows Q e o K L) q) ∧
    (ColdVanishes Q e o K x ↔ ∃ n, rc_count Q e o n ∧
      ∀ i V', RadialLe Q e o n i → RetentionAfter Q e o K L (SameRow Q o) i V' →
        SplitBlank Q e o L V' q) := by
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨h,er⟩ := (an_group w).reversible.toProbeSum.total e r
  have cell : RadialCell Q e o h q r :=
    ⟨x,v,(shell_equations (m:=o) w xx).1.mpr er,xx,read⟩
  have count := thermal_cold_count w k' two read
  let later := ∃ n, rc_count Q e o n ∧ ∀ i V', RadialLe Q e o n i →
    RetentionAfter Q e o K L (SameRow Q o) i V' → SplitBlank Q e o L V' q
  have stable : ColdVanishes Q e o K x → later := by
    intro cold
    obtain ⟨n,b,cn,nq,eb⟩ := count.mp cold
    exact ⟨n,cn,fun _ _ ni run => thermal_count_split w ee k' l' two cell cn nq eb ni run⟩
  have split : later → SplitBlank Q e o L (ReachedRows Q e o K L) q := by
    rintro ⟨n,cn,all⟩
    obtain ⟨V',run⟩ := thermal_retention_exists K L (SameRow Q o) cn
    exact thermal_split_reached run (all n V' (thermal_le_same w am_refl) run)
  have hit : SplitBlank Q e o L (ReachedRows Q e o K L) q →
      ∃ z, BlankOn Q e o L (ReachedRows Q e o K L) q z := by
    rintro ⟨z,_,hz,_⟩
    exact ⟨z,hz⟩
  have cold := fun h => count.mpr (thermal_reached_count w ee k' l' two cell h)
  exact ⟨count,⟨fun c => hit (split (stable c)),cold⟩,
    ⟨fun c => split (stable c),fun v => cold (hit v)⟩,
    ⟨stable,fun v => cold (hit (split v))⟩⟩

#print axioms thermal_reached_count
#print axioms thermal_split_reached
#print axioms thermal_cold_reached
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
