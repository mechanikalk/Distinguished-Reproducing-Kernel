import RHHeightData
import RHAxis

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

open OrbitPlane.Polar
open Concise.NativeIncidencePlane (Plus)
variable {K L U V : X → X → X → Prop}

/-- The historical six conditions at the specified marks. -/
def Six (K : X → X → X → Prop) (e f o : X) : Prop :=
  ProbeFrame K e f o ∧ DistinctAxis (Links K) e ∧ ¬ Concise.NativeIncidenceDiagram.Box (Links K) ∧
    PathEquation K e f o (K e e) ∧ WithinHeight K ∧ FillsHeight K

/-- On the compact presentation, the geometric addition and the
    intrinsic sum give literally the same name on the unit axis. -/
theorem height_plus (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y)
    (rz : Radial Q e z) (sum : IntrinsicSum Q x y z) :
    ∀ t, Plus Q e f x y t ↔ t = z := by
  have test (t : X) (h : Plus Q e f x y t) :=
    (probe_equal p (add_first p sum (p.unit_pair rx) (p.unit_pair ry) h)
      (p.unit_pair rz)).mp (fun _ _ => Iff.rfl)
  obtain ⟨u,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rx ry
  intro t
  exact ⟨test t,fun eq => (eq.symm ▸ ((test u h) ▸ h : Plus Q e f x y z))⟩

/-- Count the unit twice, then once more, in both descriptions.
    The old path test and maximal contact depth single out the same point. -/
theorem height_index (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {g : X} (d : DualTests Q e g o) (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c) :
    SuccessorPoint Q e c ∧
    (∀ i, rd_height Q e o i ↔ i=c) ∧
    (∀ i, rd_terminal Q e o i ↔ i=c) ∧
    ∀ i, SuccessorPoint Q e i →
      (Six (AtIndex Q e g o i) e g o ↔ i=c) ∧ (ReturnsAt (AtIndex Q e g o i) e g o ↔ i=c) := by
  have p := d.1.geometry.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ab := an_sum_axis w am_unit am_unit ee
  have rb := rw_exact pin ab
  have rc := rw_exact pin (an_sum_axis w ab am_unit be)
  have two := (height_plus p re re rb ee b).mpr rfl
  have three := (height_plus p rb re rc be c).mpr rfl
  have inc := p.incidence.projective_plus p.moves
  have step := (inc o e e).mpr (ops.commute p.origin (ops.plus_zero re p.origin))
  have mark : Projective.Mark Q e e := (Projective.Mark.zero p.origin).step step
  have row : ∀ i, SameRow Q i c ↔ i=c := fun _ =>
    ⟨fun h => pin rc h,fun eq => eq.symm ▸ am_refl⟩
  refine ⟨⟨b,mark.step ((inc _ _ _).mpr two),(inc _ _ _).mpr three⟩,
    fun _ => (rd_height_iff w ee be).trans (row _),
    fun _ => (rd_terminal_iff w ee be).trans (row _),?_⟩
  intro i live
  have test := (power_return_iff d live two).trans (height_plus p rb re rc be i)
  exact ⟨joint_height_iff.trans test,test⟩

/-- The six conditions, chart, reconstruction and exponent are
    statements on the same compact table. The partner is recovered
    from it and conversely, with both readings in the original units. -/
def HeightReturn (K L : X → X → X → Prop) (e o : X) : Prop :=
  let R := Links K
  ∃ g b c, Six K e g o ∧ IntrinsicChart K e g o ∧
    Agree K (HeightTable K) ∧ Agree (HeightTable (HeightTable K)) (HeightTable K) ∧
    (∀ A i k, Equivalent R (Links A) → Six A e i k → Agree A K ∧ Agree (hs_mate A) L) ∧
    Agree (hs_mate K) L ∧ Agree (hs_mate L) K ∧
    IntrinsicSum R e e b ∧ IntrinsicSum R b e c ∧ SuccessorPoint R e c ∧
    (∀ i, rd_height R e o i ↔ i=c) ∧ (∀ i, rd_terminal R e o i ↔ i=c) ∧
    ∀ i, SuccessorPoint R e i →
      (Six (AtIndex R e g o i) e g o ↔ i=c) ∧ (ReturnsAt (AtIndex R e g o i) e g o ↔ i=c)

theorem height_compact (w : rw_marked (Links K) e o f M D P) (pin : DistinctAxis (Links K) e)
    (s : rax_solution (Links K) e K L) (thin : Direction.Thin (Links K))
    (k : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z) :
    HeightReturn K L e o := by
  obtain ⟨g,st,ag⟩ := hs_compact_projective w pin (hs_face_order s).1 thin k
  have d := dual_tests_start.mpr st
  have edge := (hs_face_edges (hs_face_of s).1).reverse
  have old : Datum K e g o := dual_tests_datum.mpr ⟨move_tests d edge,
    fun x y z => (ag x y z).trans (edge.dual e true x y z)⟩
  have six : Six K e g o := joint_height_iff.mpr (datum_returns_at old)
  obtain ⟨pf,sep,box,path,within,full⟩ := id six
  obtain ⟨chart,agree,_,again,unique,_⟩ := joint_height_recovery pf sep box path within full
  obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.toProbeSum.total b e
  refine ⟨g,b,c,six,chart,agree,again,?_,(hs_mates s).1,(hs_mates s).2,
    ee,be,height_index w pin d ee be⟩
  intro A i a eq hit
  have same := unique A i a (joint_height_iff.mp hit).source eq hit.2.2.2.2.1 hit.2.2.2.2.2
  exact ⟨same,(hs_mates (hs_replace_tables (V := L) s same (fun _ _ _ => Iff.rfl))).1⟩

/-- Carry the input origin to the compact contacts before reading
    the old tests. No new choice of scale or axis is made. -/
theorem height_return (cont : hs_ongoing Q e K L) (zero : Origin Q o) :
    HeightReturn K L e o := by
  obtain ⟨shared,thin⟩ := hs_ongoing_iff.mp cont
  obtain ⟨s,pin⟩ := hs_shared_recover shared
  obtain ⟨a,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have atK := (hs_exact_bit_names w pin s k l (F := K) (.inl rfl)).1
  have row : SameRow Q o a := fun x =>
    ⟨fun h => (zero x h).elim,fun h => (ra_origin w x h).elim⟩
  have same := pin (rw_exact pin (am_null w)) row
  subst a
  obtain ⟨t,sep,_⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨j,_,_,_,_,p,k',_⟩ := au_criterion.mp (rax_solution_iff.mp t)
  have eq := (atK _).mp (ra_origin p)
  subst j
  exact height_compact p sep t thin k'

/-- Pull all six older tests into one recording on the occupied rows
    of the input. The original contact datum is the only premise. -/
theorem height_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ (e : X) (K L : X → X → X → Prop)
      (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (j a : Y)
      (U V : Y → Y → Y → Prop), rax_solution Q e K L ∧ DistinctAxis Q e ∧
      Bridge Q R F ∧ F e j ∧ ir_carry F K U ∧ ir_carry F L V ∧ Origin R a ∧
      hs_member U V (AxisReturn R j a U V ∧ HeightReturn U V j a) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨Y,R,F,j,U,V,d,ej,sep,k,l,sol⟩ := hs_occupied s pin
  have pp : DistinctAxis R j := fun {_ _} _ r => sep _ _ r
  have cont := hs_course_continue sol pp (hs_compact_thin sol sep)
  obtain ⟨a,_,_,_,_,w,u,v⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨e,K,L,Y,R,F,j,a,U,V,s,pin,d,ej,k,l,ra_origin w,
    (hs_member_rule sol _).mp ⟨axis_return w pp u v sol,height_return cont (ra_origin w)⟩⟩

#print axioms height_plus
#print axioms height_index
#print axioms height_compact
#print axioms height_return
#print axioms height_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
