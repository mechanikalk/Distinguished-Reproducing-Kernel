import ThermalBlankAdvance
import ThermalReachedRows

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

/-- Any positive recurrence under full retention is stationary.
    Quantification is over arbitrary collections, even without peaks. -/
theorem thermal_retention_period {U' V' : X → Prop} (nz : ¬ SameRow Q n o)
    (run : RetentionAfter Q e o K L U' n V') :
    (∀ z, V' z ↔ U' z) ↔ ∀ z, RetainedRows Q e o K L U' z ↔ U' z := by
  constructor
  · intro back z
    refine ⟨?_,fun uz => .inl uz⟩
    rcases thermal_retention_cases run with base|⟨_,_,prior,_,last⟩
    · exact False.elim (nz base.1)
    exact fun hit => (back z).mp ((last z).mp
      (thermal_retention_map Q e o K L (thermal_retention_keep prior) z hit))
  intro fixed
  have stay : ∀ z, V' z → U' z := by
    refine run (fun _ Y' => ∀ y, Y' y → U' y) (fun _ _ _ h => h) ?_
    exact fun _ _ _ prev _ y hit => (fixed y).mp (thermal_retention_map Q e o K L prev y hit)
  exact fun z => ⟨stay z,thermal_retention_keep run z⟩

/-- A diagonal closed collection has no peak. At each of its blank
    readings two distinct rows occur and another shell lies below. -/
theorem thermal_diagonal_closed (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) {U' : X → Prop}
    (closed : ∀ y d, U' y → K y y d → U' d) :
    (∀ x r, ¬ RadiusPeak Q e o U' x r) ∧
    (∀ q, ¬ SingleBlank Q e o L U' q) ∧
    ∀ q z, BlankOn Q e o L U' q z →
      SplitBlank Q e o L U' q ∧ ∃ a u, BlankOn Q e o L U' a u ∧ ro_less Q e o a q := by
  have step := fun {q z} (hit : BlankOn Q e o L U' q z) =>
    thermal_blank_advance w ee k' l' two closed hit
  refine ⟨?_,?_,fun _ _ hit => step hit⟩
  · rintro x r ⟨sx,xx,top⟩
    obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
    obtain ⟨_,hx,_,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
    obtain ⟨m,_,dd,rm,_⟩ := thermal_radius_step w xx
      ((shell_equations (m:=o) w xx).1.mp hx) hh hc
    exact ro_strict w (thermal_strict_weak w rm (top d m (closed x d sx kd) dd)) am_refl
  rintro q ⟨z,hz,only⟩
  exact thermal_blank_disjoint ⟨z,hz,only⟩ (step hz).1

/-- A witness of a unique blank emits a genuinely new row.
    This does not assume the collection has a maximum or came from
    a previous evaluation. -/
theorem thermal_single_growth (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e s) {U' : X → Prop}
    (one : SingleBlank Q e o L U' q) :
    ∃ z y d, BlankOn Q e o L U' q z ∧ U' y ∧ L y z o ∧ K y y d ∧
      ∀ a, U' a → ¬ SameRow Q a d := by
  obtain ⟨z,⟨read,y,uy,yz⟩,only⟩ := one
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 y
  have step : ∀ b c, SameRow Q y b → K b b c → SameRow Q d c := by
    intro b c yb kc
    obtain ⟨v,bb,data⟩ := (k' b b c).mp kc
    exact (compact_entries w k').2.1 y y d c kd ((k' y y c).mpr
      ⟨v,ap_compat w bb (am_rev yb) (am_rev yb) am_refl,data⟩)
  have hit : BlankOn Q e o L (SameRow Q y) q z := ⟨read,y,am_refl,yz⟩
  obtain ⟨split,_⟩ := thermal_blank_advance w ee k' l' two step hit
  refine ⟨z,y,d,⟨read,y,uy,yz⟩,uy,yz,kd,?_⟩
  intro a ua ad
  have test := (thermal_contact_cell w ee k' l').2
  have send : ∀ b, BlankOn Q e o L (SameRow Q d) q b → SameRow Q b z := by
    rintro b ⟨rb,c,dc,cb⟩
    exact only b ⟨rb,a,ua,(test a b).1.mpr
      (((am_trans ad dc) b).mpr ((test c b).1.mp cb))⟩
  obtain ⟨i,j,bi,bj,ij⟩ := split
  exact ij (am_trans (send i bi) (am_rev (send j bj)))

#print axioms thermal_retention_period
#print axioms thermal_diagonal_closed
#print axioms thermal_single_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
