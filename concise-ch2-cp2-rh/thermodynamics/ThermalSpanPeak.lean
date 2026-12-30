import ThermalProjectionTags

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

/-- Which pairs of readings can give this output on this sphere?
    The inputs range over all actual matched points, without a
    restriction to count labels or a grid. -/
def PeakReport (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (U' : X → Prop) (q t d a b : X) : Prop :=
  ∃ y z, PartnerProjection Q e o K L U' q t y a ∧
    PartnerProjection Q e o K L U' q t z b ∧ L y z d

/-- The next peak separates the full range of possible readings.
    The earlier count restriction on the two slots is unnecessary. -/
theorem thermal_peak_report (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x m)
    (kd : K x x d) (em : IntrinsicSum Q e m h)
    (qt : IntrinsicSum Q q t e) (pt : ro_positive Q e o t)
    (ht : am_mul Q e o h t e) (tm : am_mul Q e o t m q)
    (sphere : ∀ z, ap_value Q e o z z q → MatchedRows Q e o K L U' z)
    (same : ∀ y z, MatchedRows Q e o K L U' y → MatchedRows Q e o K L U' z →
      L y z d → SameRow Q y z) :
    ∀ a b, PeakReport Q e o K L U' q t d a b ↔
      ShellProjection Q e o m a ∧ SameRow Q a b := by
  have ph := ro_rise w (ro_diag w peak.2.1) (ro_unit w) (an_swap w em)
  intro a b
  have read := thermal_projection_transfer (a:=a) w pt ph ht tm sphere
  constructor
  · rintro ⟨y,z,left,⟨mz,_,r,B,zr,rr,tb⟩,hit⟩
    refine ⟨read.mpr ⟨y,left⟩,?_⟩
    obtain ⟨my,_,p,A,yp,pp,ta⟩ := left
    have yz := same y z my mz hit
    have pr := ap_unique w (ap_compat w yp yz am_refl am_refl) zr
    have eq := ap_unique w (ap_compat w pp pr pr am_refl) rr
    exact (am_cancel w pt.2 ta tb).mpr eq
  rintro ⟨obs,ab⟩
  obtain ⟨y,my,yy,p,A,yp,pp,ta⟩ := read.mp obs
  exact ⟨y,y,⟨my,yy,p,A,yp,pp,ta⟩,⟨my,yy,p,A,yp,pp,am_move w ta am_refl ab am_refl⟩,
    thermal_projection_diagonal w kc lp peak.2.1 kd em qt ht yy⟩

/-- Can the binary peak test on a specified collection be read from
    bounded count codes? The encoder may be multivalued. The decoder
    respects agreement of rows in each slot. -/
def ReportCode (Q : X → X → Prop) (e o : X) (A : X → Prop) (B : X → X → Prop) (n : X) : Prop :=
  ∃ (R D' : X → X → Prop),
    (∀ a, A a → ∃ i, rc_count Q e o i ∧ ro_less Q e o i n ∧ R a i) ∧
    (∀ i j u v, SameRow Q i u → SameRow Q j v → (D' i j ↔ D' u v)) ∧
    ∀ a b i j, A a → A b → R a i → R b j → (D' i j ↔ B a b)

/-- A finite tag cannot retain even the yes/no answer about the peak
    on every report. Allow arbitrary relations for encoding and for
    interpreting pairs of codes. -/
theorem thermal_peak_no_tags (w : rw_marked Q e o f M D P)
    (pm : ro_positive Q e o m) {U' : X → Prop}
    (read : ∀ a b, PeakReport Q e o K L U' q t d a b ↔
      ShellProjection Q e o m a ∧ SameRow Q a b) :
    ∀ n, rc_count Q e o n → ¬ ReportCode Q e o
      (ShellProjection Q e o m) (PeakReport Q e o K L U' q t d) n := by
  rintro n cn ⟨R,D',all,agree,decode⟩
  refine thermal_projection_tags w cn pm R all ?_
  intro a b i j ha hb ai bj ij
  have yes := (decode a a i i ha ha ai ai).mpr ((read a a).mpr ⟨ha,am_refl⟩)
  exact ((read a b).mp ((decode a b i j ha hb ai bj).mp ((agree i i i j am_refl ij).mp yes))).2

/-- For the span starts the actual projection labels themselves
    supply codes. No representatives of row classes are chosen. -/
theorem thermal_peak_grid_code (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (em : IntrinsicSum Q e m h)
    {U' : X → Prop}
    (read : ∀ a b, PeakReport Q e o K L U' q t d a b ↔
      ShellProjection Q e o m a ∧ SameRow Q a b)
    {A' : X → Prop} (grid : ∀ a, A' a → ShellProjection Q e o m a ∧ rc_count Q e o a) :
    ReportCode Q e o A' (PeakReport Q e o K L U' q t d) h := by
  have same : ∀ a b i j, SameRow Q a i → SameRow Q b j →
      (SameRow Q a b ↔ SameRow Q i j) :=
    fun _ _ _ _ ai bj => ⟨fun ab => am_trans (am_rev ai) (am_trans ab bj),
      fun ij => am_trans ai (am_trans ij (am_rev bj))⟩
  refine ⟨SameRow Q,SameRow Q,?_,same,?_⟩
  · intro a aa
    obtain ⟨obs,ca⟩ := grid a aa
    exact ⟨a,ca,(thermal_projection_count w cm ca em).1.mp obs,am_refl⟩
  intro a b i j aa _ ai bj
  exact ⟨fun ij => (read a b).mpr ⟨(grid a aa).1,(same _ _ _ _ ai bj).mpr ij⟩,
    fun hit => (same _ _ _ _ ai bj).mp ((read a b).mp hit).2⟩

#print axioms PeakReport
#print axioms thermal_peak_report
#print axioms ReportCode
#print axioms thermal_peak_no_tags
#print axioms thermal_peak_grid_code
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
