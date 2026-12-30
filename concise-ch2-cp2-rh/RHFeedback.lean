import RHChart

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
variable {K L : X → X → X → Prop}

/-- Axis labels on the flag space of the compact table are distinguished.
    The projection is injective on the unit axis even when point names
    elsewhere need not be unique. -/
theorem flag_pin (p : Spine Q e f o) (pin : DistinctAxis Q e) :
    DistinctAxis (FlagPlane Q e f) (east p) := by
  have lift := flag_lift p
  intro x y rx row
  have same := (ir_push_row lift.bridge (x := y) (y := x) rfl rfl).mp row
  have ax := lift.radial rx
  exact (lift.single ax (pin ax same).symm).symm

/-- These four conclusions share the compact contact relation, its
    frame and its mark. The orientation is realized by a two-step
    interchange. The opposite contacts come from the actual partner. -/
def FaceReturns (e : X) (K L : X → X → X → Prop) : Prop :=
  let R := Links K
  ∃ o f g M D P i H, rw_marked R e o f M D P ∧ sgl_frame R e o M ∧
    Start R e g o ∧ RootMotion R e H ∧ H e i ∧ Turn R e o i ∧
    ls_grid R e o M D ∧ ls_repeat R e o i H ∧
    sgl_frame (po_flip R o) e o (Chain (po_neg R o) M) ∧
    Concise.ContactInput.datum (po_flip R o) ∧ Equivalent (po_flip R o) (Links L) ∧
    ∃ p : Spine R e g o,
      Presented K e (FlagPlane R e g) (east p) (north p) (center p) Flag.point ∧
      ∃ N, sgl_frame (FlagPlane R e g) (east p) (center p) N ∧
        ∀ A, pmv_pair (FlagPlane R e g) A A → sgl_row (FlagPlane R e g) (east p) A

/-- Apply the four general datum lemmas which also require motions or
    presentations. Their extra hypotheses are recovered simultaneously,
    including the target axis condition on the actual flag presentation. -/
theorem joined_returns (cont : hs_ongoing Q e K L) :
    hs_member K L (FaceReturns e K L) := by
  obtain ⟨shared,thin⟩ := hs_ongoing_iff.mp cont
  obtain ⟨s,pin⟩ := hs_shared_recover shared
  obtain ⟨t,d,input⟩ := hs_exact_decode s pin (Links K) (.inl (fun _ _ => Iff.rfl))
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp t)
  obtain ⟨off,onL⟩ := hs_face_order s
  have links : Equivalent (po_flip (Links K) o) (Links L) := by
    rcases au_pair w k l with h|h
    · exact h.2
    exact (off ((h.1 e e).mpr onL)).elim
  obtain ⟨g,st,ag⟩ := hs_compact_projective w d off thin k
  have p := weak_sketch_iff.mp st.1
  have anc := st.from_contact
  have ab : Abelian (Links K) e g := (commute_abelian p).mp st.2.1
  have lift := flag_lift p
  have ls := rw_restore w d
  have fr := (ls_frame.mp ⟨f,D,ls⟩).1
  have row : sgl_row (Links K) e D := fun x u v => (ls_universal ls).1 e x u v
  have grid := ls_grid_of fr input w.2.2.2.2.1 row
  obtain ⟨H,root⟩ := root_exists w
  obtain ⟨i,hi,ei,_⟩ := root_data w root
  obtain ⟨J,_,_,pair,_⟩ := id root
  have again := ls_repeat_of_datum (ls_base ls) input pair ei
  obtain ⟨swap,other⟩ := pure_back_flip st fr input
  have moved := pure_back_transport (e := e) (o := o) (E := east p) (O := center p)
    lift.bridge.flip rfl rfl (flag_pin p d) fr input
  refine (hs_member_rule s _).mp ⟨o,f,g,M,D,P,i,H,w,fr,st,root,ei,hi,grid,again,
    swap,other,links,p,⟨lift.onto,rfl,flag_drawing p anc ab,?_⟩,moved⟩
  intro x y z
  exact (dual_on_flags p anc true x y z).trans (ag x.point y.point z.point).symm

#print axioms flag_pin
#print axioms joined_returns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
