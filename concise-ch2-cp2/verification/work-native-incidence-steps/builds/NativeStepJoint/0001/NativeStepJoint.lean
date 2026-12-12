import NativeStepCoupling
import NativeStepMeaning

/-! The universal statement at address 29 concerns every relabeling
of the actual relation by a complex model. Each such relabeling proves
the radial reversal clause at address 17, in every dimension and for
every mark. Both equations range over the same points and relation. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.TransferBook
open NativeRelationSelection (orthogonal)
open NativeReturnObservations (overlap_star)
open NativeCompletedScalarAlgebra (star star_one star_add star_zero)
open NativeSelection (overlap)
open NativeClosureProof
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def Joint (Q : X → X → Prop) (e f i : X) :=
  Journal.Equation (Journal.meaning Q e f i) ∧ Equation (meaning Q e f i)

theorem realized_symmetry {m : Nat} (l : Relabel (@orthogonal m) Q) (e : X) :
    RadialSymmetry Q e := by
  intro x a _ h
  obtain ⟨u,rfl⟩ := l.onto x
  obtain ⟨v,rfl⟩ := l.onto a
  have ht : 1+overlap u v=0 := (l.respects u v).mpr h
  have hs := congrArg star ht
  rw [star_add,star_one,overlap_star,star_zero] at hs
  exact (l.respects v u).mp hs

theorem linked (Q : X → X → Prop) (e f i : X) :
    Linked (fun m => Relabel (@orthogonal m) Q) (Journal.meaning Q e f i) (meaning Q e f i) :=
  ⟨Iff.rfl,Iff.rfl,fun _ l => realized_symmetry l e⟩

/-- No claim of either interpretation has to be supplied as a seed. -/
theorem joint_full :
    Joint Q e f i ↔ Full (Journal.meaning Q e f i) (meaning Q e f i) :=
  (linked Q e f i).exact

theorem joint_chart : Joint Q e f i ↔ MarkedChart Q e f i := by
  constructor
  · intro h
    exact ((joint_full.mp h).2 15).mpr (by decide)
  · intro h
    have g := h.motions
    exact ⟨(Journal.live_point.mpr g.point).1,(live_iff.mpr g).1⟩

theorem joint_ground : Joint Q e f i ↔ MotionGround Q e f i :=
  joint_chart.trans motion_chart.symm

theorem joint_unique {Y : Type} {R : Y → Y → Prop} {a b c : Y}
    (h : Joint Q e f i) (g : Joint R a b c) :
    (∀ n, Journal.meaning Q e f i n ↔ Journal.meaning R a b c n) ∧
    (∀ n, meaning Q e f i n ↔ meaning R a b c n) :=
  (linked Q e f i).unique (linked R a b c) h g

/-- A geometric consequence of the joint equations. The old 35
statements recover two-sided inverses and anisotropy in particular. -/
theorem Joint.foundations (h : Joint Q e f i) :
    Foundations Q e f ∧ Journal.meaning Q e f i 26 ∧ Journal.meaning Q e f i 27 ∧
    Journal.meaning Q e f i 28 ∧ CodeAgreement Q e f := by
  obtain ⟨u,v⟩ := joint_full.mp h
  exact ⟨(u 25).mpr (by decide),(u 26).mpr (by decide),(u 27).mpr (by decide),
    (u 28).mpr (by decide),(v 13).mpr (by decide)⟩

def JointPair (k j : X → X → X) :=
  let Q := Incidence k
  ∃ e f i, Joint Q e f i ∧ JointSecants Q e f k j

theorem joint_pair (k j : X → X → X) : JointPair k j ↔ MotionPair k j := by
  constructor
  · rintro ⟨e,f,i,h,g⟩
    exact ⟨e,f,i,joint_ground.mp h,g⟩
  · rintro ⟨e,f,i,h,g⟩
    exact ⟨e,f,i,joint_ground.mpr h,g⟩

#print axioms realized_symmetry
#print axioms linked
#print axioms joint_full
#print axioms joint_chart
#print axioms joint_unique
#print axioms Joint.foundations
#print axioms joint_pair
end Concise.NativeIncidenceDiagram.TransferBook
