import FramePull

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.EventFrame
open Probes (Entries)
open SectionBalance SectionLimit CycleForms PhaseGrowth SectionGlue

variable {F : Type} [Fld F] {a b : F} {X U : Pt F} {d : Pt F → Pt F}

variable {M : Pt F → Pt F → Prop} {Y Z V W : Pt F}

/-- Two reciprocal multipliers read at the same live input.
    Agreement of their diagonal outputs fixes both norms. -/
theorem pull_twin_read (nx : X≠po) (cross : a†*b=𝟙)
    (same : compactPoint (sm a X) (sm a X)=compactPoint (sm b X) (sm b X)) : a=b := by
  have cube : cu (𝟙+h (sm a X) (sm a X))=cu (𝟙+h (sm b X) (sm b X)) :=
    congrArg Prod.fst same
  have eq := add_cancel (fixed_cube (by rw [cjA,cj1,read_diag_fixed])
    (by rw [cjA,cj1,read_diag_fixed]) cube)
  rw [h_sm_left,h_sm_right,h_sm_left,h_sm_right,←mulA,←mulA] at eq
  have sameNorm : a†*a=b†*b := by
    apply mul_cancel (norm_ne nx)
    rw [mulC (h X X),mulC a†,mulC (h X X),mulC b†]
    exact eq
  obtain ⟨ha,_,ab⟩ := crossed_norms cross
  rw [←sameNorm] at ab
  rcases square_cases (ab.trans (mul1 (𝟙 : F)).symm) with good|bad
  · exact (crossed_unit cross).mp good
  exact False.elim (cone_strict cone_one ha Fld.one_ne_zero (by rw [bad,addN]))

/-- At a single live input the diagonal in the new table must
    be independent of the chosen image. No value is specified. -/
theorem pull_single_iff (step : ∀ Y U, M Y U → Update compactPoint negPoint po M Y U)
    (nx : X≠po) :
    (∀ U V, M X U → M X V → compactPoint U U=compactPoint V V) ↔
      (∀ Y U, M Y U → Reuse compactPoint negPoint po M Y U) := by
  constructor
  · intro same Y U cell
    obtain ⟨a,b,_,_,sa,_,ab,rfl,all⟩ := orbit_pair step cell
    have cross : a†*b=𝟙 := by rw [sa,neg_mul,ab,neg_neg]
    have eq := pull_twin_read nx cross (same _ _ (all X nx).1 (all X nx).2)
    exact copy_branch (step _ _ cell).1.1 sa ((paired_equal ab).mpr eq) (fun _ nz => (all _ nz).1)
  intro keep U V u v
  exact (recurrent_diagonal.mp ⟨M,keep,u⟩).2.trans (recurrent_diagonal.mp ⟨M,keep,v⟩).2.symm

/-- The two outputs lie on the same axis. One common contact,
    even away from the axis, therefore determines the output. -/
theorem pull_shared_contact (u : compactPoint (compactPoint U U) W=po)
    (v : compactPoint (compactPoint V V) W=po) : compactPoint U U=compactPoint V V := by
  have cell (P : Pt F) (z : compactPoint (compactPoint P P) W=po) :
      W.1† * (compactPoint P P).1= -𝟙 := by
    have eq := (zero_cell _ _).mp z
    change (compactPoint P P).1 * W.1† + 𝟘 * W.2†= -𝟙 at eq
    rw [zero_mul,add0,mulC] at eq
    exact eq
  have live : W.1†≠𝟘 := fun e => neg_one_ne_zero (by
    have bad := cell U u
    rw [e,zero_mul] at bad
    exact bad.symm)
  exact pair_eq (mul_cancel live ((cell U u).trans (cell V v).symm)) rfl

/-- Just one new contact common to the images' diagonal labels
    is equivalent to keeping all old triangles. -/
theorem pull_single_contact (step : ∀ Y U, M Y U → Update compactPoint negPoint po M Y U)
    (nx : X≠po) :
    (∃ W, ∀ U, M X U → compactPoint (compactPoint U U) W=po) ↔
      (∀ Y U, M Y U → Reuse compactPoint negPoint po M Y U) := by
  constructor
  · rintro ⟨W,hit⟩
    exact (pull_single_iff step nx).mp (fun _ _ u v => pull_shared_contact (hit _ u) (hit _ v))
  intro keep
  have live : compactPoint X X≠po := fun e => diag_live X (congrArg Prod.fst e)
  obtain ⟨W,w⟩ := nbr live
  refine ⟨W,fun U u => ?_⟩
  rw [(recurrent_diagonal.mp ⟨M,keep,u⟩).2]
  exact (zero_cell _ _).mpr w

/-- Use the new reading at one image as the scale for another.
    No original temperature or diagonal occurs in the comparison. -/
theorem pull_visible_iff (step : ∀ Y U, M Y U → Update compactPoint negPoint po M Y U)
    (nx : X≠po) :
    (∀ U V, M X U → M X V →
      History.Visible (Entries (compactPoint (F:=F))) pe pf (compactPoint U U) V) ↔
      (∀ Y U, M Y U → Reuse compactPoint negPoint po M Y U) := by
  refine Iff.trans ?_ (pull_single_iff step nx)
  constructor
  · intro seen U V u v
    have eq := cone_complement (visible_cone (seen U V u v)) (visible_cone (seen V U v u))
      (by fring)
    exact pair_eq (neg_inj (neg_unique eq)).symm rfl
  intro same U V u v
  rw [same U V u v]
  exact visible_self V

#print axioms pull_twin_read
#print axioms pull_single_iff
#print axioms pull_shared_contact
#print axioms pull_single_contact
#print axioms pull_visible_iff
end Concise.FieldModel.EventFrame
