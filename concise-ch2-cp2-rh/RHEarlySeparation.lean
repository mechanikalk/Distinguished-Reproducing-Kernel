import RHEarlyTimes
import RHEarlyPhase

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- All asymmetry is already visible in the comparison of a reference
    name and the unit. This implication uses the whole table. -/
theorem early_distinction (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) :
    (∃ x y, ¬ Contact.Match Q x y y x) ↔
      ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp whole
  constructor
  · rintro ⟨x,y,ne⟩
    obtain ⟨i,r⟩ := total x y
    have diff : ¬ Contact.Match Q i e e i :=
      fun m => ne (raw_chain r.2.1 (raw_flip (raw_chain (raw_transpose sym r.2.1) m)))
    rcases contact_reach sym loop run (frame_direction.mp r.1) with z|⟨H,G,p,h⟩
    · apply False.elim
      apply diff
      intro A B q a b ia _
      have blank := (sc_origin (repeat_paired.mp q) ia).mp z
      exact ⟨fun t => (blank e t).elim,fun t => (z b (sym _ _ t)).elim⟩
    obtain ⟨j,je⟩ := p.2.1.2.1 e
    exact ⟨H,G,i,j,p,h,je,fun ij => diff (early_rename sym loop run
      (early_adjoint sym loop run p h je) (am_rev ij)).2.1⟩
  rintro ⟨_,_,i,_,p,ei,je,ne⟩
  have dir := frame_direction.mpr ((p.1.2.2 ei e).mp am_unit)
  exact ⟨i,e,fun m => ne (raw_unique sym loop run
    (raw_of_match sym loop run dir m) (early_adjoint sym loop run p ei je))⟩

/-- A difference in the two readings supplies a single motion for
    both slots whose square moves the reference. This extracts the
    unit-preserving motion from the paired changes. -/
theorem early_common (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (slide : Slide Q f N) (oe : N o e)
    (phase : ∃ H G i j, sc_pair Q H G ∧ H e i ∧ G j e ∧ ¬ SameRow Q i j) :
    ∃ D r t, Contact.Paired Q D D ∧ D e r ∧ D r t ∧ ¬ Contact.Row Q e t := by
  obtain ⟨H,G,i,j,p,ei,je,ne⟩ := phase
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have closed := repeat_closure sym loop run
  have comm : hs_pair_order Q := early_order sym loop zero rot fe run slide oe
  obtain ⟨_,D,_,d,sq,_⟩ := hs_cross_squares sym comm
    (fun h => hs_closure_axes zero sym closed h) off closed (fun z => z e loop) p
  obtain ⟨r,er⟩ := d.1.1 e
  obtain ⟨t,rt⟩ := d.1.1 r
  obtain ⟨u,iu⟩ := p.2.1.1 i
  have tu := sq e i u ei iu r t er rt
  exact ⟨D,r,t,repeat_paired.mpr d,er,rt,fun et =>
    ne ((ge_rows (sc_swap sym p) iu je).mpr (am_rev (am_trans et tu)))⟩

/-- A local diagonal test yields the order distinction and the full
    path grid before geometric placement or construction of a chart. -/
theorem early_grid (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (diag : ∀ x a, Q x e → RawRead Q e x x a → Origin Q a → False) :
    (∃ x y, ¬ Contact.Match Q x y y x) ∧
    (∃ D r t, Contact.Paired Q D D ∧ D e r ∧ D r t ∧ ¬ Contact.Row Q e t) ∧
    ∃ U, dc_grid Q e o U := by
  have phase := early_phase sym loop zero rot fe slide oe whole cover diag
  have run := ((raw_whole sym loop).mp whole).1
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  refine ⟨(early_distinction sym loop whole).mpr phase,
    early_common sym loop zero rot fe run slide oe phase,?_⟩
  obtain ⟨_,_,i,j,p,ei,je,ne⟩ := phase
  apply hs_order_grid sym (early_order sym loop zero rot fe run slide oe) zero off
    ⟨_,_,i,j,pmv_of p,ei,je,ne⟩
  intro a ea
  rcases repeat_roots sym loop run a ea with z|⟨_,_,u,q,eu,ua⟩
  · exact .inl z
  exact .inr ⟨_,_,u,pmv_of q,eu,ua⟩

#print axioms early_distinction
#print axioms early_common
#print axioms early_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
