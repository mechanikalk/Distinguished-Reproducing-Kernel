import RHKernelBound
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

/-- When a sum of nonnegative increments returns to the initial row,
    the first increment vanishes. -/
theorem thermal_gap_vanishes (w : rw_marked Q e o f M D P)
    (xa : IntrinsicSum Q x a y) (na : ro_real_square Q e o a)
    (yz : RadialLe Q e o y z) (xz : SameRow Q x z) : SameRow Q a o := by
  rcases ro_cases w a with az|nz
  · exact az
  exact False.elim (ro_strict w (thermal_strict_weak w ⟨a,⟨na,nz⟩,xa⟩ yz) xz)

/-- Comparison of two actual compact diagonals by the radii of their inputs. -/
theorem thermal_diagonal_le (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y s)
    (xi : K x x i) (yd : K y y d) (rs : RadialLe Q e o r s) :
    RadialLe Q e o i d ∧ (SameRow Q i d ↔ SameRow Q r s) := by
  obtain ⟨h,hx,hi⟩ := (hs_compact w).mp ((k' _ _ _).mp xi)
  obtain ⟨k,ky,kd⟩ := (hs_compact w).mp ((k' _ _ _).mp yd)
  have rh := (shell_equations (m:=o) w xx).1.mp hx
  have sk := (shell_equations (m:=o) w yy).1.mp ky
  obtain ⟨p,np,rp⟩ := rs
  have hp := an_swap w (az_rotate w (an_swap w rp) (an_swap w rh) (an_swap w sk))
  obtain ⟨g,ig,ng,gp⟩ := cube_loss w (compact_positive w hx).1
    (compact_positive w ky) hi kd hp np
  have zero : SameRow Q i d ↔ SameRow Q g o :=
    ⟨fun eq => thermal_gap_vanishes w ig ng (thermal_le_same w am_refl) eq,
     fun gz => (rc_add_zero w gz).mp ig⟩
  exact ⟨⟨g,ng,ig⟩,zero.trans (gp.trans
    ⟨fun pz => (rc_add_zero w pz).mp rp,
     fun eq => thermal_gap_vanishes w rp np (thermal_le_same w am_refl) eq⟩)⟩

/-- Both faces obey the same test. A cell reaches the largest diagonal's
    squared radius precisely on a coincident pair at that diagonal.
    All ties therefore return a single output row. -/
theorem thermal_cell_peak (w : rw_marked Q e o f M D P)
    (cell : CellBound Q e o x y i j a b)
    (id' : RadialLe Q e o i d) (jd : RadialLe Q e o j d)
    (pd : ro_positive Q e o d) (dd : am_mul Q e o d d s)
    (aa : ap_value Q e o a a t) :
    RadialLe Q e o t s ∧
    (SameRow Q t s ↔ SameRow Q x y ∧ SameRow Q i d) ∧
    (SameRow Q t s ↔ SameRow Q a d) := by
  obtain ⟨pi,pj,star,diag,r,u,g,ij,ab,ug,ng,gz⟩ := cell
  have tu := ap_unique w aa (norm_pair_axis w ⟨b,star,ab⟩)
  have rd := am_star_axis w (ro_self w pd.1)
  obtain ⟨p,di,_⟩ := am_total w rd i
  have rp := thermal_le_scale w pi.1 jd ij (aq_comm w di (ad_axis w ij))
  have ps := thermal_le_scale w pd.1 id' di dd
  have rs := thermal_le_trans w rp ps
  have ds := norm_pair_axis w (p:=d) ⟨d,ro_self w pd.1,dd⟩
  have equal : SameRow Q t s → SameRow Q x y ∧ SameRow Q i d := by
    intro ts
    have us := am_trans (am_rev tu) ts
    have go := thermal_gap_vanishes w ug ng rs us
    have ur := (rc_add_zero w go).mp ug
    have sr := am_trans (am_rev us) ur
    obtain ⟨q,nq,rq⟩ := rp
    have qo := thermal_gap_vanishes w rq nq ps (am_rev sr)
    have sp := am_trans sr ((rc_add_zero w qo).mp rq)
    exact ⟨gz.mp go,(am_cancel w pd.2 di dd).mpr (am_rev sp)⟩
  have back : SameRow Q a d → SameRow Q t s :=
    fun ad => ap_unique w (ap_compat w aa ad ad am_refl) ds
  have hit : SameRow Q x y ∧ SameRow Q i d → SameRow Q a d :=
    fun h => am_trans (diag h.1) h.2
  exact ⟨thermal_le_trans w (thermal_le_same w tu)
    (thermal_le_trans w ⟨g,ng,ug⟩ rs),⟨equal,fun h => back (hit h)⟩,
    ⟨fun ts => hit (equal ts),back⟩⟩

#print axioms thermal_gap_vanishes
#print axioms thermal_diagonal_le
#print axioms thermal_cell_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
