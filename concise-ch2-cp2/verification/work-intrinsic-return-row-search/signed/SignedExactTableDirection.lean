import SignedExactMiddle
import SignedExactQuiet
import SignedExactAdmission

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e o i f z : X}

/-- A live point and a ray missing its column cannot both lie on
    the reference line. The two named candidates can be tested there.
    The ray need not be assumed live, nor the point a chosen unit. -/
theorem hs_exact_table_direction (s : hs_exact_local Q e o)
    (live : ¬ Origin Q i) (quiet : sx_quiet Q f i) :
    ¬ Aligned Q e i ∨ ¬ Aligned Q e f := by
  rcases hs_exact_local_decide s i with ei|off
  · right
    intro ef
    obtain ⟨_,_,access,_,_⟩ := hs_exact_local_base s
    obtain ⟨H,J,h,hi⟩ := (access ei).resolve_left
      (fun row => live (fun t hit => s.2.1 t ((row t).mpr hit)))
    obtain ⟨a,_,k,ke,⟨_,_,p,ea,_⟩,⟨_,_,q,ak,_⟩⟩ := hs_exact_local_middle s
    have ek := (q.1.2.2 ak e).mp ((p.1.2.2 ea e).mp am_unit)
    obtain ⟨t,kt⟩ := h.2.1.1 k
    have it := h.2.2 hi kt (s.1 _ _ ke)
    have et := (h.2.1.2.2 kt e).mp ek
    have ft : Aligned Q f t := by
      rcases access ef with row|⟨_,_,m,move⟩
      · exact hs_col_blank (fun u hit => s.2.1 u ((row u).mpr hit)) t
      exact total_aligned_flip ((m.1.2.2 move t).mp (total_aligned_flip et))
    obtain ⟨u,fu,iu⟩ := rw_hit s.1 (rw_line.mpr ft) it
    exact quiet u fu iu
  exact .inl off

/-- An old blank row returns i. Requiring its directional readings
    to be reproduced at i on just one ray produces an actual outside
    point. There is no requirement here that K be a valid solution. -/
theorem hs_exact_table_entry (s : hs_exact_local Q e o)
    (links : Equivalent Q (Links K)) (blank : Origin Q z)
    (entry : ConstantRow K z i) (same : Same Q f z i) :
    ¬ Aligned Q e i ∨ ¬ Aligned Q e f := by
  have live : ¬ Origin Q i := by
    intro empty
    obtain ⟨pin,_,_,_,_⟩ := hs_exact_local_base s
    have eq := ((pin i).mp (hs_axis_zero empty)).trans ((pin z).mp (hs_axis_zero blank)).symm
    subst i
    exact blank z ((links z z).mpr (.inl ⟨z,z,entry z,entry⟩))
  exact hs_exact_table_direction s live (fun t ft hit => blank t ((same t ft).mpr hit))

/-- On the original carrier the named datum is equivalent to the
    shorter test and one directional reading preserved from a constant
    blank row to its output. Either comparison can supply that row,
    according to which face has the original contacts. -/
theorem hs_exact_table_iff :
    Concise.ContactInput.datum Q ↔
      ∃ e o K f, hs_exact_local Q e o ∧ Equivalent Q (Links K) ∧
        ConstantRow K o e ∧ Same Q f o e := by
  constructor
  · intro h
    obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨o,j,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
    have zero := ra_origin w
    have live := pmx_live w.1 (ra_step w)
    have scan := hs_exact_scan_build (hs_exact_rows_identity.mp h).1 live pin zero
    have full := hs_exact_exchange_iff.mpr ⟨scan,live⟩
    obtain ⟨_,_,⟨f,_,quiet⟩,_⟩ := hs_exact_quiet_iff.mp full
    have same : Same Q f o e := fun t ft =>
      ⟨fun hit => (zero t hit).elim,fun hit => (quiet t ft hit).elim⟩
    have test := (hs_exact_local_iff.mp full).1
    rcases au_pair w k l with ⟨side,_⟩|⟨side,_⟩
    · exact ⟨e,o,K,f,test,side,(hs_constant_cells w k l).1.mpr ⟨am_refl,am_refl⟩,same⟩
    exact ⟨e,o,L,f,test,side,(hs_constant_cells w k l).2.mpr ⟨am_refl,am_refl⟩,same⟩
  rintro ⟨e,o,K,f,test,links,entry,same⟩
  have outside := (hs_exact_table_entry test links test.2.1 entry same).resolve_left
    (fun miss => miss am_unit)
  exact hs_exact_exchange_datum.mpr ⟨e,o,hs_exact_local_iff.mpr ⟨test,f,outside⟩⟩

/-- A single productive reply already contains the required reading.
    Take its shift at the old constant row. Saturation and comparison
    of other output entries play no role in finding the direction. -/
theorem hs_exact_table_productive (s : hs_exact_local (Links K) e o)
    (row : ConstantRow K z i) (blank : Origin (Links K) z)
    (reply : Productive K i f z) :
    ¬ Aligned (Links K) e i ∨ ¬ Aligned (Links K) e f := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,slide,zi,_⟩,_⟩ := reply
  exact hs_exact_table_entry s (fun _ _ => Iff.rfl) blank row (slide.along zi)

/-- The trial may have a different reference and blank. The full
    comparison restores the input table itself at its own mark. -/
theorem hs_exact_table_return (s : hs_exact_local (Links K) e o)
    (r : ReturnsAt K i f z) :
    hs_exact_exchange (Links K) e o ∧ rax_solution (Links K) i K (hs_dual K) := by
  have hit : Productive K i f z := ⟨z,i,i,(r.read z i i).mp (r.1.1 i)⟩
  have outside : ∃ x, ¬ Aligned (Links K) e x :=
    (hs_exact_table_productive s r.1.1 r.1.2.1 hit).elim
      (fun h => ⟨i,h⟩) (fun h => ⟨f,h⟩)
  have full := hs_exact_local_iff.mpr ⟨s,outside⟩
  exact ⟨full,(hs_exact_admission r).mp (hs_exact_exchange_datum.mpr ⟨e,o,full⟩)⟩

theorem hs_exact_table_whole (s : hs_exact_local (Links K) e o)
    (whole : WholeComparison K) :
    hs_exact_exchange (Links K) e o ∧ Concise.ContactInput.datum (Links K) ∧
      ∃ i f z, ReturnsAt K i f z ∧ rax_solution (Links K) i K (hs_dual K) := by
  obtain ⟨i,f,z,r⟩ := comparison_one.mp whole
  obtain ⟨full,sol⟩ := hs_exact_table_return s r
  exact ⟨full,hs_exact_exchange_datum.mpr ⟨e,o,full⟩,i,f,z,r,sol⟩

#print axioms hs_exact_table_direction
#print axioms hs_exact_table_entry
#print axioms hs_exact_table_iff
#print axioms hs_exact_table_productive
#print axioms hs_exact_table_return
#print axioms hs_exact_table_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
