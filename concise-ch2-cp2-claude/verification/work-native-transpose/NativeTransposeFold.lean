import NativeTransposeProjection

/-! Read directly from an unmarked table. Ranging over both compatible measurement graphs gives the same output at each operation. -/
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

def FoldCells (K : X → X → X → Prop)
    (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (x y z : X) :=
  ∃ A, Projects K A ∧ FromCells A op x y z

def FoldInverse (K : X → X → X → Prop) (x y : X) :=
  ∃ A, Projects K A ∧ CellInverse A x y

structure Folded (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) : Prop where
  compact : Agree (FoldCells K MovementCell) K
  partner : Agree (FoldCells K PartnerCell) (Dual Q e false)
  quadrance : Agree (FoldCells K MotionQ) (MotionQ Q e f o)
  spread : Agree (FoldCells K MotionT) (MotionT Q e f o)
  plus : Agree (FoldCells K ShiftAdd) (ShiftAdd Q e f o)
  minus : Agree (FoldCells K MotionMinus) (MotionMinus Q e f o)
  times : Agree (FoldCells K CentreMul) (CentreMul Q e f o)
  powers : Agree (FoldCells K MotionPower) (MotionPower Q e f o)
  both : Agree (FoldCells K MotionBoth) (MotionBoth Q e f o)
  either : Agree (FoldCells K MotionEither) (MotionEither Q e f o)
  inverse : ∀ x y, FoldInverse K x y ↔ CentreMul Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, FoldInverse K x y ∧ FoldInverse K y x ∧ ∀ z, FoldInverse K x z ∨ FoldInverse K z x → z=y

theorem Reconstructs.fold (h : Reconstructs Q e f o K) : Folded Q e f o K := by
  have r := (h.projects (A:=MotionQ Q e f o)).mpr (.inl fun _ _ _ => Iff.rfl)
  have d := h.decode (h.projects.mp r)
  have read (op : (X → X → Prop) → X → X → X → X → X → X → Prop) (L : X → X → X → Prop)
      (k : ∀ {A}, Decoded Q e f o K A → Agree (FromCells A op) L) :
      Agree (FoldCells K op) L := by
    intro x y z
    exact ⟨fun ⟨_,t,w⟩ => (k (h.decode (h.projects.mp t)) x y z).mp w,
      fun w => ⟨_,r,(k d x y z).mpr w⟩⟩
  have inv (x y : X) : FoldInverse K x y ↔ CentreMul Q e f o x y e :=
    ⟨fun ⟨_,t,w⟩ => ((h.decode (h.projects.mp t)).inverse x y).mp w,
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

theorem Extracts.fold (t : Extracts K e f o) :
    Agree (FoldCells K MovementCell) (MovementCell (Touches K o) e f o) := by
  intro x y z
  refine ⟨fun ⟨_,v,k⟩ => ((t.build.decode (t.projects.mp v)).compact _ _ _).mp k,?_⟩
  have r := t.build.two.1
  exact fun k => ⟨_,t.projects.mpr (t.build.reads.mp r),(r.2.2 x y z).mpr k⟩

theorem Extracts.recover (t : Extracts K e f o) :
    Reconstructs (Touches K o) e f o (FoldCells K MovementCell) :=
  t.build.replace t.fold

theorem fold_fixed : HasTranspose K ↔
    (∃ x y z, K x y z) ∧ Agree K (FoldCells K MovementCell) := by
  constructor
  · rintro ⟨e,f,o,t⟩
    have r := (transpose_model.mp t).fold.compact
    obtain ⟨_,_,v⟩ := t.1.1.used
    exact ⟨⟨_,_,o,v⟩,fun x y z => (r x y z).symm⟩
  rintro ⟨⟨x,y,z,k⟩,g⟩
  obtain ⟨_,⟨_,_,_,t,_⟩,_⟩ := (g x y z).mp k
  have r := t.recover.replace g
  exact ⟨_,_,_,transpose_model.mpr (r.under r.both.1)⟩

#print axioms FoldCells
#print axioms FoldInverse
#print axioms Folded
#print axioms Reconstructs.fold
#print axioms Extracts.fold
#print axioms Extracts.recover
#print axioms fold_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
