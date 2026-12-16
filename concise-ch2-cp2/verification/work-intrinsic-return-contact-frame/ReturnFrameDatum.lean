import ReturnFramePeriod
import ReturnFrameMarks

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- The input tests the old and new labels only on steps whose old
label meets the reference. The transverse bridge has one calibration
test. There is no column motion or distinguished polarity in this test. -/
def cf_frame (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x y, M x y → Q x e →
    (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
    (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b)) ∧
  ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D ∧
    ∃ u v t, M f u ∧ M u v ∧ Radial Q f t ∧ Q f t ∧ Q v t

def cf_datum (Q : X → X → Prop) :=
  (∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
  ∃ e o M, cf_frame Q e o M

/-- Both marks have intrinsic roles before using the product test. -/
theorem cf_unmarked (h : cf_frame Q e o M) :
    e≠o ∧ Origin Q o ∧ co_turns Q e o ∧ cf_seed Q e o M := by
  obtain ⟨sym,s,l,f,d,q,b,fe,t,_⟩ := h
  have trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D :=
    ⟨f,d,q,b,fe,t⟩
  have ne := cf_marks sym s l trial
  have free := cf_free sym s ne trial
  have turn := cf_turns sym s free l trial
  have zero := cf_origin sym s free l trial
  exact ⟨ne,zero,turn,cf_seed_of sym s zero turn⟩

/-- On the original incidence exactly one of two observations suffices
to calibrate the displacement. The proof of exclusion follows below. -/
theorem cf_cases (h : cf_frame Q e o M) :
    uc_base Q e o M ∨ (Q e e ∧ uc_base (po_flip Q o) e o (Chain (po_neg Q o) M)) := by
  obtain ⟨_,_,turn,g⟩ := cf_unmarked h
  obtain ⟨sym,s,_,_,_,q,b,fe,_,c⟩ := h
  rcases (cf_period g turn q b fe).mp c with loop|free
  · exact .inr ⟨loop,cf_loop_base g turn loop⟩
  exact .inl ⟨sym,s,free,turn⟩

theorem cf_frame_of (sym : ∀ x y, Q x y → Q y x) (s : ex_shift Q e o M)
    (turns : co_turns Q e o) (ne : e≠o)
    (test : Q e e ∨ ∀ x, Radial Q e x → ¬ M x x) : cf_frame Q e o M := by
  obtain ⟨f,D,q,b,fe,t⟩ := turns.2
  have free := cf_moved sym s turns ne
  have g := cf_seed_of sym s (mt_origin sym s free turns) turns
  exact ⟨sym,s,cf_align sym s free turns,f,D,q,b,fe,t,
    (cf_period g turns q b fe).mpr test⟩

theorem cf_plain (h : uc_base Q e o M) : cf_frame Q e o M :=
  cf_frame_of h.1 h.2.1 h.2.2.2 (mt_ne h.2.1 (h.2.2.1 e (.inl rfl))) (.inr h.2.2.1)

theorem cf_other (h : uc_base Q e o M) (r : Equivalent (po_flip Q o) P)
    (sym : ∀ x y, P x y → P y x) :
    cf_frame P e o (Chain (po_neg Q o) M) := by
  have g := cf_of_base h
  exact cf_frame_of sym (cf_move_step r (cf_step g))
    (cf_move_turns r (cf_turn_change g h.2.2.2)) (mt_ne h.2.1 (h.2.2.1 e (.inl rfl)))
    (.inl ((r _ _).mp (cf_calibrated h)))

/-- The reverse construction classifies a putative column motion by
addition on the adjusted relation. Neither the scalar field nor the
eventual solution is used. -/
theorem cf_recover (sym : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (h : uc_base (ProbeHit Q D) e o M) : ∃ N, cf_frame Q e o N := by
  have p := uc_column sym d
  have g := cf_of_base h
  rcases cf_sign g p (fun _ _ _ xy yz => uc_twice sym d h.1 xy yz) with fixed|neg
  · have r : Equivalent (ProbeHit Q D) Q := by
      intro x y
      obtain ⟨v,yv⟩ := d.1.1 y
      exact (Iff.intro (h.1 _ _) (h.1 _ _)).trans ((fixed yv x).trans
        ((Iff.intro (h.1 _ _) (h.1 _ _)).trans (lm_undo sym d h.1 yv x)))
    exact ⟨M,cf_plain (cf_move_base r h)⟩
  have r : Equivalent (po_flip (ProbeHit Q D) o) Q := by
    intro x y
    obtain ⟨v,yv⟩ := d.1.1 y
    exact (cf_read g (cf_opposite g) (neg yv)).trans (lm_undo sym d h.1 yv x)
  exact ⟨_,cf_other h r sym⟩

/-- Eliminate the column motion at fixed marks, before the test for
simultaneous products. The displacement can change with the face. -/
theorem cf_marked :
    (∃ M, cf_frame Q e o M) ↔
      (∀ x y, Q x y → Q y x) ∧ ∃ D M, sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o M := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨h.1,?_⟩
    rcases cf_cases h with b|⟨_,b⟩
    · exact ⟨Eq,M,sc_refl Q,cf_move_base (fun x y => (identity_probe x y).symm) b⟩
    exact ⟨_,_,(cf_opposite (cf_unmarked h).2.2.2).1,b⟩
  rintro ⟨sym,_,_,d,h⟩
  exact cf_recover sym d h

/-- The simultaneous product observations stay on Q and are unchanged.
The new datum removes the entire existential column motion. -/
theorem cf_exact : cf_datum Q ↔ uc_datum Q := by
  constructor
  · rintro ⟨test,e,o,M,h⟩
    obtain ⟨sym,D,N,d,b⟩ := cf_marked.mp ⟨M,h⟩
    obtain ⟨_,_,_,_,_,trial⟩ := b.2.2.2.2
    exact ⟨sym,test,e,o,D,N,d.1,fun _ _ _ xy xz => sc_row d xy xz,by
      obtain ⟨_,_,_,_,_,_,_,⟨j,_,ej⟩,_⟩ := (trial e (.inl rfl)).resolve_left
        (mt_ne b.2.1 (b.2.2.1 e (.inl rfl)))
      obtain ⟨a,ea⟩ := d.1.1 e
      obtain ⟨b,jb⟩ := d.1.1 j
      exact ⟨_,_,_,_,ea,jb,ej,(d.2.2 ea jb).mp ej⟩,b⟩
  rintro ⟨sym,test,e,o,D,M,l,r,k,g⟩
  exact ⟨test,e,o,cf_recover sym (uc_local sym l r k g) g⟩

#print axioms cf_frame
#print axioms cf_datum
#print axioms cf_unmarked
#print axioms cf_cases
#print axioms cf_frame_of
#print axioms cf_plain
#print axioms cf_other
#print axioms cf_recover
#print axioms cf_marked
#print axioms cf_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
