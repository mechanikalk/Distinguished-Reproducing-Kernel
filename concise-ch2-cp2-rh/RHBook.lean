import RHFeedback
import RHAxis
import RHSmallRecord
import RHHeight
import RHExchange
import RHEuler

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

variable {K L U V : X → X → X → Prop} {H : X → X → Prop} {Z T : Prop}

/-- A family over one carrier, contact relation, marked frame, turn,
    root motion and ordered pair of tables. -/
def OnFrame :=
  ∀ X : Type, (X → X → Prop) → X → X → X →
    (X → X → Prop) → (X → X → Prop) → (X → X → Prop) → X → (X → X → Prop) →
    (X → X → X → Prop) → (X → X → X → Prop) →
    ∀ (Y : Type) (R : Y → Y → Prop) (a b c : Y), (Y → X) → Spine R a b c → Prop

/-- The hypotheses available for specializing a theorem. All of them
    are supplied together by a single occupied solution below. -/
def AtSolution (B : OnFrame) : Prop :=
  ∀ (X : Type) (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop)
    (i : X) (H : X → X → Prop) (K L : X → X → X → Prop)
    (Y : Type) (R : Y → Y → Prop) (a b c : Y) (F : Y → X) (sp : Spine R a b c),
    Concise.ContactInput.datum Q → rw_marked Q e o f M D P → DistinctAxis Q e →
    rax_solution Q e K L → Origin Q o → Turn Q e o i → RootMotion Q e H →
    H e i → pmx_map Q M → M o e → rw_step Q e f M →
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) →
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z) →
    hs_shared Q e K L → hs_ongoing Q e K L → ProbeReturn Q e K L → NativeLaws Q e o K L →
    dc_marked Q e o f M D P → ls_marked Q e o f M D → sgl_frame Q e o M →
    cpx_base Q e o M → sx_quiet Q e f → Bridge Q Q D → D f e →
    (∀ x y, Q x y → Q y x) →
    Presented K e R a b c F → Drawing R a b c → Anchor R a →
    Direction.Mobile R a b c → ReciprocalPanel R a b c → Panel R a b c →
    Concise.NativeIncidenceDiagram.PencilMoves R a b → Concise.NativeIncidenceDiagram.Reflection R a b c →
    Concise.NativeIncidenceDiagram.Projection R a b → Direction.Thin R → Origin R c →
    ProbeLaws Q e o K L → AxisReturn Q e o K L → HeightReturn K L e o →
    EulerLaws Q e o i (Walk M H o) →
    B X Q e o f M D P i H K L Y R a b c F sp

/-- The frame is fixed before the proposition and family are varied.
    The same endpoint contains the original statements, the consequences
    for this frame, and the rule needed to repeat the reading. -/
def Registers (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o f M D P i H, ∃ (Y : Type) (R : Y → Y → Prop) (a b c : Y) (F : Y → X) (sp : Spine R a b c),
    Presented K e R a b c F ∧ Origin Q o ∧ rw_marked Q e o f M D P ∧ RootMotion Q e H ∧
    H e i ∧ Turn Q e o i ∧ (∃ A, FullReply K A) ∧
    ∀ (Z : Prop) (B : OnFrame), Z → AtSolution B →
      ∀ W U V T, hs_course K L W U V T →
        hs_ongoing Q e U V ∧ (hs_member U V T ↔ W) ∧
        hs_member U V (Z ∧ B X Q e o f M D P i H K L Y R a b c F sp ∧ B X Q e o f M D P i H U V Y R a b c F sp ∧
          Concise.ContactInput.datum Q ∧ hs_shared Q e U V ∧ ProbeReturn Q e U V ∧ AxisReturn Q e o U V ∧ HeightReturn U V e o ∧
        EulerLaws Q e o i (Walk M H o) ∧ NativeLaws Q e o U V ∧
          Readback Q e o U V ∧ Presented U e R a b c F ∧ FaceReturns e U V ∧
          (∀ A, A ↔ hs_member U V A))

/-- Supply the local geometric hypotheses and their compact presentation
    in the same application. No input carrier or motion is changed. -/
theorem apply_frame {Y : Type} {R : Y → Y → Prop} {a b c : Y} {F : Y → X} {B : OnFrame} (sp : Spine R a b c)
    (h : AtSolution B) (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sol : rax_solution Q e K L) (hi : Turn Q e o i) (root : RootMotion Q e H) (ei : H e i)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cont : hs_ongoing Q e K L) (chart : Presented K e R a b c F) :
    B X Q e o f M D P i H K L Y R a b c F sp := by
  have ls := rw_restore w pin
  have draw := chart.2.2.1
  have p := draw.spine
  have mob := (planar_iff.mp draw.plane).mobile p.origin
  have panel := mob.panel
  have datum := hs_exact_criterion.mpr ⟨e,K,L,sol,pin⟩
  exact h X Q e o f M D P i H K L Y R a b c F sp datum w pin sol (ra_origin w) hi root ei
    w.2.1 w.2.2.1 w.2.2.2.2.2.2.1 k l (hs_at_pair sol pin) cont (probe_return sol pin)
    (native_laws w pin k l) (frame_interchange w) ls (ls_frame.mp ⟨f,D,ls⟩).1
    (ls_base ls) w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1 w.1
    chart draw (p.step_iff.mp draw.2.2.2.1) mob panel panel.toPanel
    panel.toPanel.moves panel.toPanel.reflection panel.toPanel.projection mob.thin p.origin
    (probe_total w pin k l) (axis_return w pin k l sol) (height_return cont (ra_origin w))
    (euler_laws w pin hi root)

/-- Recover the frame once. Recompute the specializations at each endpoint
    using the same motions, unit, origin and orientation. -/
theorem registers_of_ongoing (cont : hs_ongoing Q e K L) : Registers Q e K L := by
  obtain ⟨sol,pin⟩ := hs_shared_recover (hs_ongoing_iff.mp cont).1
  have datum := hs_exact_criterion.mpr ⟨e,K,L,sol,pin⟩
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨H,root⟩ := root_exists w
  obtain ⟨i,hi,ei,_⟩ := root_data w root
  have start := (cont True K L True hs_course_start).2.2.2.2.1
  obtain ⟨Y,R,a,b,c,F,chart⟩ := presented_at cont
  refine ⟨o,f,M,D,P,i,H,Y,R,a,b,c,F,chart.2.2.1.spine,chart,ra_origin w,w,root,ei,hi,start,?_⟩
  intro Z B hz h W U V T path
  have atStart := apply_frame chart.2.2.1.spine h w pin sol hi root ei k l cont chart
  obtain ⟨live,_,read⟩ := hs_later cont path
  obtain ⟨u,v,_⟩ := hs_course_exact sol pin path
  have here := hs_replace_tables sol u v
  have k' := fun x y z => (u x y z).trans (k x y z)
  have l' := fun x y z => (v x y z).trans (l x y z)
  have native := native_laws w pin k' l'
  have shared := hs_at_pair here pin
  have again := presented_again chart u
  have atEnd := apply_frame chart.2.2.1.spine h w pin here hi root ei k' l' live again
  have rule := hs_member_rule here
  refine ⟨live,read,(rule _).mp ⟨hz,atStart,atEnd,datum,shared,probe_return here pin,
    axis_return w pin k' l' here,height_return live (ra_origin w),euler_laws w pin hi root,native,?_,again,
    hs_member_read (joined_returns live),rule⟩⟩
  intro A C E R later
  obtain ⟨c,d,g⟩ := hs_course_exact here pin later
  have next := hs_member_rule (hs_replace_tables here c d)
  exact ⟨(next R).symm.trans g,(next _).mp (native_laws w pin
    (fun x y z => (c x y z).trans (k' x y z)) (fun x y z => (d x y z).trans (l' x y z)))⟩

/-- Arbitrary inputs can have several names for a row. The whole
    inventory is available on the occupied rows in one presentation. -/
theorem registers_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ (e : X) (K L : X → X → X → Prop)
      (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (j : Y) (U V : Y → Y → Y → Prop),
      Bridge Q R F ∧ F e j ∧ (∀ a b, SameRow R a b → a=b) ∧
      (∀ x y a, Radial Q e x → F x a → F y a → y=x) ∧
      ir_carry F K U ∧ ir_carry F L V ∧ hs_member U V (Registers R j U V) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨Y,R,F,j,U,V,d,ej,sep,k,l,sol⟩ := hs_occupied s pin
  have cont := hs_course_continue sol (fun {_ _} _ r => sep _ _ r) (hs_compact_thin sol sep)
  exact ⟨e,K,L,Y,R,F,j,U,V,d,ej,sep,fun _ _ _ rx xa ya =>
    pin rx ((hs_row_names d sep ya xa).mpr rfl),k,l,(hs_member_rule sol _).mp
      (registers_of_ongoing cont)⟩

/-- One read at the start recovers the comparison law. -/
theorem registers_read : Registers Q e K L → hs_ongoing Q e K L := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,all⟩
  have b : AtSolution (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) := by
    unfold AtSolution
    intros
    exact True.intro
  exact (all True _ True.intro b True K L True hs_course_start).1

/-- Reconstruct the original input from a single record on occupied rows.
    No forward construction of a frame is used to read that record. -/
theorem registers_recover {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop}
    {j : Y} {A B : Y → Y → Y → Prop}
    (d : Bridge Q R F) (ej : F e j) (sep : ∀ a b, SameRow R a b → a=b)
    (ax : ∀ x y a, Radial Q e x → F x a → F y a → y=x)
    (k : ir_carry F K A) (l : ir_carry F L B)
    (record : hs_member A B (Registers R j A B)) :
    Concise.ContactInput.datum Q := by
  have cont := registers_read (hs_member_read record)
  have sol := (hs_shared_recover (hs_ongoing_iff.mp cont).1).1
  refine hs_exact_criterion.mpr ⟨e,K,L,hs_row_pull d ej k l sol,?_⟩
  intro x y rx row
  obtain ⟨a,xa⟩ := d.left x
  obtain ⟨b,yb⟩ := d.left y
  have eq := (hs_row_names d sep yb xa).mp row
  exact ax x y a rx xa (eq ▸ yb)

/-- One witness precedes the choice of *all* recorded statements. -/
theorem common_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Registers Q e K L := by
  obtain ⟨X,Q,e,K,L,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,e,K,L,registers_of_ongoing h⟩

/-- A joint record of a whole conjunction and its local consequences,
    together with a productive reply and restart at every finite endpoint. -/
def Book (Z : Prop) (B : OnFrame) : Prop :=
  ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D P : X → X → Prop)
    (i : X) (H : X → X → Prop) (K L : X → X → X → Prop)
    (Y : Type) (R : Y → Y → Prop) (a b c : Y) (F : Y → X) (sp : Spine R a b c),
    Registers Q e K L ∧ Presented K e R a b c F ∧ rw_marked Q e o f M D P ∧ RootMotion Q e H ∧ H e i ∧ Turn Q e o i ∧
    (∃ A, FullReply K A) ∧
    hs_member K L (Z ∧ B X Q e o f M D P i H K L Y R a b c F sp) ∧
    ∀ W U V T, hs_course K L W U V T →
      hs_ongoing Q e U V ∧ (hs_member U V T ↔ W) ∧
      hs_member U V (Z ∧ B X Q e o f M D P i H K L Y R a b c F sp ∧ B X Q e o f M D P i H U V Y R a b c F sp ∧
        Concise.ContactInput.datum Q ∧ hs_shared Q e U V ∧ ProbeReturn Q e U V ∧ AxisReturn Q e o U V ∧ HeightReturn U V e o ∧
        EulerLaws Q e o i (Walk M H o) ∧ NativeLaws Q e o U V ∧
        Readback Q e o U V ∧ Presented U e R a b c F ∧ FaceReturns e U V ∧
        (∀ A, A ↔ hs_member U V A))

theorem model_book (Z : Prop) (B : OnFrame) (p : Z) (inst : AtSolution B) : Book Z B := by
  obtain ⟨X,Q,e,K,L,reg⟩ := common_model
  obtain ⟨o,f,M,D,P,i,H,Y,R,a,b,c,F,sp,chart,_,w,r,ei,hi,next,all⟩ := id reg
  have cont := all Z B p inst
  obtain ⟨_,_,initial⟩ := cont True K L True hs_course_start
  obtain ⟨z,start,_,_,shared,_⟩ := hs_member_read initial
  have sol := (hs_shared_recover shared).1
  exact ⟨X,Q,e,o,f,M,D,P,i,H,K,L,Y,R,a,b,c,F,sp,reg,chart,w,r,ei,hi,next,(hs_member_rule sol _).mp ⟨z,start⟩,cont⟩

/-- Reading back the original conjunction requires no validity premise. -/
theorem book_read (Z : Prop) (B : OnFrame) (h : Book Z B) : Z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,saved,_⟩ := h
  exact (hs_member_read saved).1

#print axioms apply_frame
#print axioms registers_of_ongoing
#print axioms registers_from_datum
#print axioms registers_read
#print axioms registers_recover
#print axioms common_model
#print axioms model_book
#print axioms book_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
