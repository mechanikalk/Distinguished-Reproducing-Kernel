import NativeTranslationTwo
import NativeTranslationGroup

/-! Identify the locally selected point, compare the two entries exactly and recover the laws of addition. -/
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

theorem TwoCells.unique (c : TwoCells Q e f o a) (d : MotionCore Q e f o)
    (k : TwoCells Q e f o b) : a=b :=
  let p := c.spine d
  (Seed.moves p.incidence p.moves).cancel p.origin (c.opposite p) (k.opposite p)

theorem TwoCells.point (c : TwoCells Q e f o a) (d : MotionCore Q e f o) :
    IntrinsicSum Q e a o ∧ IntrinsicSum Q a e o ∧ Q a e ∧
    (∀ z, Recorded Q e f o e z ↔ z=e) ∧ (∀ z, Recorded Q e f a e z ↔ z=o) := by
  have p := c.spine d
  have h := c.opposite p
  have m := Seed.moves p.incidence p.moves
  have l := p.incidence.projective_plus p.moves
  have row := seed_row p (generated_stable Q e f).seed
  have a0 := recorded_zero p (p.unit_form h)
  have single := (cell_from_origin.mp (origin_test.mpr (replays_iff.mpr (c.start d)))).values o e
  obtain ⟨_,_,v⟩ := single
  exact ⟨((l _ _ _).mpr h).2.2.2,((l _ _ _).mpr (m.commute p.origin h)).2.2.2,
    c.2.2.1 e (row e),fun z =>
      ⟨fun r => (v z r).symm.trans (v e (row e)),fun eq => eq.symm ▸ row e⟩,
    fun z => ⟨c.2.2.2 z,fun eq => eq.symm ▸ a0⟩⟩

theorem TwoCells.laws (c : TwoCells Q e f o a) (d : MotionCore Q e f o) :
    SumLaws Q o := by
  obtain ⟨z,r⟩ := c.2.1
  obtain ⟨_,s⟩ := recording_sum r
  exact initial_laws d ⟨a,fun n => n _ (c.2.2.1 z r),c.1⟩ s

def LocalWitness (Q : X → X → Prop) (e f o : X) :=
  ∃ a, TwoCells Q e f o a ∧ IntrinsicSum Q e a o ∧ IntrinsicSum Q a e o ∧
    Q a e ∧ (∀ z, Recorded Q e f o e z ↔ z=e) ∧ (∀ z, Recorded Q e f a e z ↔ z=o) ∧
    ∀ b, TwoCells Q e f o b → b=a

theorem LocalTest.witness (h : LocalTest Q e f o) : LocalWitness Q e f o := by
  obtain ⟨d,a,c⟩ := h
  obtain ⟨l,r,k,v,w⟩ := c.point d
  exact ⟨a,c,l,r,k,v,w,fun _ b => b.unique d c⟩

theorem LocalTest.laws (h : LocalTest Q e f o) : SumLaws Q o :=
  let ⟨d,_,c⟩ := h
  c.laws d

#print axioms TwoCells.unique
#print axioms TwoCells.point
#print axioms TwoCells.laws
#print axioms LocalWitness
#print axioms LocalTest.witness
#print axioms LocalTest.laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
