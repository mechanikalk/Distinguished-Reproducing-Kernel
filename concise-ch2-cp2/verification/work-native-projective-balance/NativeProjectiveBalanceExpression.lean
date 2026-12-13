import NativeProjectiveBalanceBinary

/-! Require symmetry to survive expansion on the whole state. Only preservation in one direction is needed. Exact equality of the action systems follows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Survives (J K : X → X → X → Prop) (o : X) :=
  ∀ M N, Action J o M N → Action K o M N

def ReproductionLaw (K : X → X → X → Prop) :=
  let J := Extract K
  Markable J ∧ Agree K (Expand J) ∧
    ∀ o e, ConstantRow J o e → Survives J K o

theorem action_under (g : Agree K L) (a : Action K o M N) : Action L o M N :=
  ⟨parallel_under g.edges a.rows,parallel_under g.edges a.cols,a.left,a.right,
    fun u v z => (g _ _ z).symm.trans ((a.labels u v z).trans (g _ _ z))⟩

theorem keep (d : Admits K e f o) (g : Agree L (Expand K)) (a : Survives K L o) :
    Reversal K e o := by
  have t : Agree L (Reread K) := fun x y z => (g x y z).trans (d.returned x y z)
  have r : Persists K o := fun M N m => action_under t (a M N m)
  exact (reversal_iff d.1).mpr (d.input.sound.survival.1.mp r)

theorem Admits.closes (d : Admits K e f o) (g : Agree L (Expand K)) (r : Reversal K e o) :
    Fixed L e f o := by
  have h := d.input.sound
  have l : Agree L (Dual (KernelEdges K) e true) := fun x y z =>
    (g x y z).trans ((d.returned x y z).trans (h.dual x y z))
  exact fixed_datum.mpr (regenerate d.1.spine d.anchor ((reversal_iff d.1).mp r) l
    (L:=Dual (KernelEdges K) e false) (fun _ _ _ => Iff.rfl)).1

theorem Fixed.reproduction (d : Fixed K e f o) : ReproductionLaw K := by
  refine ⟨d.extract.markable,d.expand,?_⟩
  intro u v h
  obtain rfl := (d.extract.input.sound.constant _ h).1
  exact fun M N => (d.actions M N).mpr

theorem ReproductionLaw.fixed (h : ReproductionLaw K) (d : Frame (Extract K) e f o)
    (r : ConstantRow (Extract K) o e) : Fixed K e f o := by
  have a : Admits (Extract K) e f o := ⟨d,fun x y z k => (h.2.1 x y z).mp k.1 e f o d r⟩
  exact a.closes h.2.1 (keep a h.2.1 (h.2.2 o e r))

theorem reproduction_iff : ReproductionLaw K ↔ Recovered K := by
  constructor
  · intro h
    obtain ⟨_,_,_,m,r⟩ := h.1
    exact ⟨_,_,_,h.fixed m r⟩
  · rintro ⟨_,_,_,h⟩
    exact h.reproduction

#print axioms Survives
#print axioms ReproductionLaw
#print axioms action_under
#print axioms keep
#print axioms Admits.closes
#print axioms Fixed.reproduction
#print axioms ReproductionLaw.fixed
#print axioms reproduction_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
