import NativeTransposeFixed

/-! One complete untagged measurement graph reconstructs both signed tables, both compact measurements and the scalar operations. Every output below uses the same decoder. -/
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

structure Decoded (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) : Prop where
  prior : MotionRecovery Q e f o K A
  live : LiveReading A
  fixed : CellReturn A
  frame : ReadingFrame A e f o
  compact : Agree (FromCells A MovementCell) K
  partner : Agree (FromCells A PartnerCell) (Dual Q e false)
  test : SymmetryTest (FromCells A MovementCell) e f o
  quadrance : Agree (FromCells A MotionQ) (MotionQ Q e f o)
  spread : Agree (FromCells A MotionT) (MotionT Q e f o)
  plus : Agree (FromCells A ShiftAdd) (ShiftAdd Q e f o)
  minus : Agree (FromCells A MotionMinus) (MotionMinus Q e f o)
  times : Agree (FromCells A CentreMul) (CentreMul Q e f o)
  powers : Agree (FromCells A MotionPower) (MotionPower Q e f o)
  both : Agree (FromCells A MotionBoth) (MotionBoth Q e f o)
  either : Agree (FromCells A MotionEither) (MotionEither Q e f o)
  inverse : ∀ x y, CellInverse A x y ↔ CentreMul Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, CellInverse A x y ∧ CellInverse A y x ∧ ∀ z, CellInverse A x z ∨ CellInverse A z x → z=y

theorem Reconstructs.motions (h : Reconstructs Q e f o K) : MotionState Q e f o K :=
  motion_state.mpr (translation_state.mpr (cell_state.mpr (extends_iff.mpr h)))

theorem Reconstructs.decode (h : Reconstructs Q e f o K) (v : MotionGraph Q e f o A) :
    Decoded Q e f o K A := by
  have m := h.motions
  have t := m.either A v
  have r := reading_frame m.motion v
  have g := t.1.edges
  have s := (direct_dual.mp h).1
  have p := s.1.spine
  have c := r.read MovementCell (Dual (Flow.Contact A) e true) (fun k => movement_cell k.1.spine)
  have b := r.read PartnerCell (Dual (Flow.Contact A) e false) (fun k => partner_cell k.1.spine)
  have eq : Agree (FromCells A MovementCell) K :=
    fun x y z => (c x y z).trans (((h.under g).both.2.1 x y z).symm)
  have w := h.replace eq
  have l := cell_fixed.mpr t.2.1
  have n := read_gram p s.from_contact (near_form p)
  have inv (x y : X) := (read_inv r x y).trans (t.1.inverse x y)
  refine ⟨t,l.1,l.2,r,eq,fun x y z => (b x y z).trans (g.dual e false x y z).symm,
    symmetry_test.mpr (transpose_model.mpr (w.under w.both.1)),
    fun x y z => (r.quadrance x y z).trans ((g.quadrance e true x y z).symm.trans
      (exists_congr fun u => (n x y z u).symm)),
    fun x y z => (r.spread x y z).trans ((g.spread e true x y z).symm.trans
      (exists_congr fun u => (n x y u z).symm)),
    fun x y z => (read_op r _ x y z).trans (t.1.plus x y z),
    fun x y z => (read_op r _ x y z).trans (t.1.minus x y z),
    fun x y z => (read_op r _ x y z).trans (t.1.times x y z),
    fun x y z => (read_op r _ x y z).trans (t.1.powers x y z),
    fun x y z => (read_op r _ x y z).trans (t.1.both x y z),
    fun x y z => (read_op r _ x y z).trans (t.1.either x y z),inv,?_⟩
  intro x rx nx
  obtain ⟨y,_,_,a,b,u⟩ := m.inverse x rx nx
  exact ⟨y,(inv _ _).mpr a,(inv _ _).mpr b,
    fun z k => u z (k.imp (inv _ _).mp (inv _ _).mp)⟩

theorem live_bootstrap : LiveReading A ∧ CellReturn A ↔
    ∃ e f o, Decoded (Flow.Contact A) e f o (FromCells A MovementCell) A := by
  refine ⟨fun k => ?_,fun ⟨_,_,_,d⟩ => ⟨d.live,d.fixed⟩⟩
  obtain ⟨e,f,o,m,v⟩ := cell_fixed.mp k
  have r := reading_frame m v
  exact ⟨e,f,o,(direct_dual.mpr ⟨motion_test.mp m,
    r.read _ _ (fun s => movement_cell s.1.spine)⟩).decode v⟩

#print axioms Decoded
#print axioms Reconstructs.motions
#print axioms Reconstructs.decode
#print axioms live_bootstrap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
