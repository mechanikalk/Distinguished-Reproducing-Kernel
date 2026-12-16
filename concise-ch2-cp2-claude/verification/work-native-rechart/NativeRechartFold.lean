import NativeRechartArithmetic

/-! Select either measurement existentially. This removes all frame and reading choices from the input of each operation. -/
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

def ChartFold (K : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ A, ChartProjects K A ∧ ChartRead A op x y z

def ChartFoldInverse (K : X → X → X → Prop) (x y : X) :=
  ∃ A, ChartProjects K A ∧ ChartInverse A x y

structure ChartResults (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) : Prop where
  compact : Agree (ChartFold K ChartVolume) K
  partner : Agree (ChartFold K ChartPartner) (Dual Q e false)
  quadrance : Agree (ChartFold K MotionQ) (MotionQ Q e f o)
  spread : Agree (ChartFold K MotionT) (MotionT Q e f o)
  plus : Agree (ChartFold K ShiftAdd) (ShiftAdd Q e f o)
  minus : Agree (ChartFold K MotionMinus) (MotionMinus Q e f o)
  times : Agree (ChartFold K CentreMul) (CentreMul Q e f o)
  powers : Agree (ChartFold K MotionPower) (MotionPower Q e f o)
  both : Agree (ChartFold K MotionBoth) (MotionBoth Q e f o)
  either : Agree (ChartFold K MotionEither) (MotionEither Q e f o)
  inverse : ∀ x y, ChartFoldInverse K x y ↔ CentreMul Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, ChartFoldInverse K x y ∧ ChartFoldInverse K y x ∧ ∀ z, ChartFoldInverse K x z ∨ ChartFoldInverse K z x → z=y

theorem Reconstructs.chart_fold (h : Reconstructs Q e f o K) : ChartResults Q e f o K := by
  have r := chart_projects.mpr ((h.projects (A:=MotionQ Q e f o)).mpr (.inl fun _ _ _ => Iff.rfl))
  have d := h.arithmetic_chart (h.projects.mp (chart_projects.mp r))
  have read (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (L : X → X → X → Prop)
      (k : ∀ {A}, ChartArithmetic Q e f o K A → Agree (ChartRead A op) L) :
      Agree (ChartFold K op) L := by
    intro x y z
    exact ⟨fun ⟨_,t,w⟩ => (k (h.arithmetic_chart (h.projects.mp (chart_projects.mp t))) x y z).mp w,
      fun w => ⟨_,r,(k d x y z).mpr w⟩⟩
  have inv (x y : X) : ChartFoldInverse K x y ↔ CentreMul Q e f o x y e :=
    ⟨fun ⟨_,t,w⟩ => ((h.arithmetic_chart (h.projects.mp (chart_projects.mp t))).inverse x y).mp w,
      fun w => ⟨_,r,(d.inverse x y).mpr w⟩⟩
  refine ⟨read _ _ (fun t => t.compact),
    read _ _ (fun t => t.partner),
    read _ _ (fun t => t.quadrance),
    read _ _ (fun t => t.spread),
    read _ _ (fun t => t.plus),
    read _ _ (fun t => t.minus),
    read _ _ (fun t => t.times),
    read _ _ (fun t => t.powers),
    read _ _ (fun t => t.both),
    read _ _ (fun t => t.either),inv,?_⟩
  intro x rx nx
  obtain ⟨y,_,_,a,b,u⟩ := h.motions.inverse x rx nx
  exact ⟨y,(inv _ _).mpr a,(inv _ _).mpr b,
    fun z k => u z (k.imp (inv _ _).mp (inv _ _).mp)⟩


def Recharted (K : X → X → X → Prop) := ChartFold K ChartVolume

theorem recharted (K : X → X → X → Prop) : Agree (Recharted K) (Rebuilt K) :=
  fun _ _ _ => exists_congr fun A => and_congr chart_projects (read_volume A _ _ _)

theorem chart_exact :
    Agree K (Recharted K) ↔ Agree K (Rebuilt K) :=
  ⟨fun v x y z => (v x y z).trans (recharted _ _ _ _),
    fun v x y z => (v x y z).trans (recharted _ _ _ _).symm⟩

#print axioms ChartFold
#print axioms ChartFoldInverse
#print axioms ChartResults
#print axioms Reconstructs.chart_fold
#print axioms Recharted
#print axioms recharted
#print axioms chart_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
