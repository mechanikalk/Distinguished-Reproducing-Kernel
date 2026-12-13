import NativeContactRead

/-! Decode both projective measurements, scalar graphs and inverses before the label-return test. -/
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

structure CutArithmetic (A : X → X → X → Prop) (r s : X) (Q : X → X → Prop) (e f o : X) : Prop where
  contact : Equivalent (Cut A r s) Q
  marks : ∀ a, (CutUnit A r s a ↔ a=e) ∧ (CutZero A r s a ↔ a=o)
  quadrance : Agree (CutRead A r s RowQuadrance) (RowQuadrance Q e f o)
  spread : Agree (CutRead A r s RowSpread) (RowSpread Q e f o)
  opposite : ∀ x y q t, CutOpposite A r s x y q t ↔ OppositeMeasure Q e f o x y q t
  plus : Agree (CutRead A r s FactorPlus) (FactorPlus Q e f o)
  minus : Agree (CutRead A r s FactorMinus) (FactorMinus Q e f o)
  times : Agree (CutRead A r s FactorTimes) (FactorTimes Q e f o)
  powers : Agree (CutRead A r s FactorPower) (FactorPower Q e f o)
  both : Agree (CutRead A r s FactorBoth) (FactorBoth Q e f o)
  either : Agree (CutRead A r s FactorEither) (FactorEither Q e f o)
  inverse : ∀ x y, CutInverse A r s x y ↔ FactorTimes Q e f o x y e
  unique : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, CutInverse A r s x y ∧ CutInverse A r s y x ∧
      ∀ z, CutInverse A r s x z ∨ CutInverse A r s z x → z=y

theorem cut_arithmetic (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) (c : Q r s) :
    CutArithmetic A r s Q e f o := by
  have mul := cut_read h v c FactorTimes Projective.times
    (fun g x y z => (factor_mul g.sample x y z).trans (centre_mul g.spine _ _ _)) (fun d => d.times e)
  have inv (x y : X) : CutInverse A r s x y ↔ FactorTimes Q e f o x y e := by
    refine ⟨?_,fun t => ⟨_,_,_,_,cut_frame h v c,t⟩⟩
    rintro ⟨_,_,_,_,k,t⟩
    obtain ⟨_,rfl,_⟩ := cut_pinned h v c k
    exact (mul _ _ _).mp ⟨_,_,_,_,k,t⟩
  refine ⟨contact_cut h v c,cut_marks h v c,
    cut_read h v c _ (fun P b => quadrance P b true)
      (fun g x y z => exists_congr fun _ => g.arithmetic.compact x y z _)
      (fun d => d.quadrance e true),
    cut_read h v c _ (fun P b => spread P b true)
      (fun g x y z => exists_congr fun _ => g.arithmetic.compact x y _ z)
      (fun d => d.spread e true),
    cut_opposite h v c,
    cut_read h v c _ Projective.plus
      (fun g x y z => (g.arithmetic.plus x y z).trans (shift_add g.spine _ _ _)) (fun d => d.plus e),
    cut_read h v c _ Projective.minus
      (fun g x y z => (g.arithmetic.minus x y z).trans (motion_minus g.spine _ _ _)) (fun d => d.minus e),
    mul,cut_read h v c _ Projective.exponent
      (fun g x y z => (g.arithmetic.powers x y z).trans (motion_power g.spine _ _ _)) (fun d => d.exponent e),
    cut_read h v c _ Projective.both
      (fun g x y z => (g.arithmetic.both x y z).trans (motion_both g.spine _ _ _)) (fun d => d.both e),
    cut_read h v c _ Projective.either
      (fun g x y z => (g.arithmetic.either x y z).trans (motion_either g.spine _ _ _)) (fun d => d.either e),
    inv,?_⟩
  intro x rx nx
  obtain ⟨_,_,_,a,b,u⟩ := h.arithmetic.inverse x rx nx
  exact ⟨_,(inv _ _).mpr a,(inv _ _).mpr b,fun z k => u z (k.imp (inv _ _).mp (inv _ _).mp)⟩

#print axioms CutArithmetic
#print axioms cut_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
