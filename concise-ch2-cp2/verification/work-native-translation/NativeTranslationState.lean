import NativeTranslationLaws

/-! The self-test and the conclusions carried by either complete compact measurement graph. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure MotionState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) : Prop where
  motion : MotionTest Q e f o
  prior : TranslationState Q e f o K
  shifts : ∀ a x y, BySlides Q o a x y ↔ IntrinsicSum Q a x y
  returns : ∀ a M, ReturnsMove Q e f o a M →
    Slide Q f (SaturateRows Q M) ∧ (∀ x y, SaturateRows Q M x y ↔ IntrinsicSum Q a x y) ∧
    (∀ z, LoopLabel Q e f o z ↔ z=e) ∧ ∀ b N, PivotMove Q e f o b N → a=b
  table : ∀ D, Transport K D → D o o ∧ (∀ x y z u v w, D x u → D y v → D z w →
      (IntrinsicSum (KernelEdges K) x y z ↔ IntrinsicSum (KernelEdges K) u v w)) ∧
    ∀ a M, PivotMove (KernelEdges K) e f o a M → ¬ Transport K M
  values : ∀ x y, (∃ q t, ReadGram Q e f o (NearForm Q e f o) x y q t ∧ ShiftAdd Q e f o t q e ∧
      ∀ u v, ReadGram Q e f o (NearForm Q e f o) x y u v → u=q ∧ v=t) ∧
    ((∃ q t, ReadGram Q e f o (FarForm Q e f o) x y q t) ↔ FreePair Q x y)
  bits : ∀ x, MotionBit Q e f o x ↔ x=o ∨ x=e
  inverse : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ CentreMul Q e f o x y e ∧ CentreMul Q e f o y x e ∧
      ∀ z, CentreMul Q e f o x z e ∨ CentreMul Q e f o z x e → z=y
  quadrance : MotionRecovery Q e f o K (MotionQ Q e f o)
  spread : MotionRecovery Q e f o K (MotionT Q e f o)
  either : ∀ A, MotionGraph Q e f o A → MotionRecovery Q e f o K A

theorem motion_state : MotionState Q e f o K ↔ TranslationState Q e f o K := by
  refine ⟨fun h => h.prior,fun h => ?_⟩
  have m := motion_local.mpr h.localTest
  have p := m.marked.frame.1
  refine ⟨m,h,fun _ _ _ => by_slides p,?_,fun _ => table_motion h.table,motion_values m.marked,
    motion_bit_cases p,fun _ => motion_inverse p,motion_recovery h (.inl fun _ _ _ => Iff.rfl),
    motion_recovery h (.inr fun _ _ _ => Iff.rfl),fun _ => motion_recovery h⟩
  intro a M k
  exact ⟨k.pivot.slide m.1,k.pivot.graph m.1,
    fun _ => ⟨k.loop m.1,fun eq => eq.symm ▸ loop_seed Q e f o⟩,fun _ _ => k.pivot.same m.1⟩

theorem motion_bootstrap : MotionTest Q e f o ↔ MotionState Q e f o (Recorded Q e f) :=
  motion_local.trans (local_return.trans motion_state.symm)

theorem motion_table : TableTest K e f o ↔ MotionState (KernelEdges K) e f o K :=
  table_bootstrap.trans motion_state.symm

theorem motion_repeat : HasMotion Q ↔ ∀ P, ColumnSteps Q P → Equivalent Q P ∧ HasMotion P ∧
    ∀ e f o K, ExtendsCells Q e f o K → MotionState P e f o K := by
  refine has_motion.trans (translation_repeat.trans ?_)
  exact forall_congr' fun _ => imp_congr Iff.rfl (and_congr Iff.rfl
    (and_congr has_motion.symm (forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => imp_congr Iff.rfl motion_state.symm)))

theorem motion_fixed : Regenerates A ↔ ∃ e f o K,
    MotionState (Flow.Contact A) e f o K ∧ MotionGraph (Flow.Contact A) e f o A :=
  ⟨fun ⟨_,_,_,m,v⟩ => ⟨_,_,_,_,motion_bootstrap.mp m,v⟩,
    fun ⟨_,_,_,_,h,v⟩ => ⟨_,_,_,h.motion,v⟩⟩

#print axioms MotionState
#print axioms motion_state
#print axioms motion_bootstrap
#print axioms motion_table
#print axioms motion_repeat
#print axioms motion_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
