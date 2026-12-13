import NativeTranslationShift
import NativeTranslationSlide

/-! Addition is determined on rows by any compatible probe sum. Every such sum has
the same two-sided inverses at the unique origin. -/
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


structure SumLaws (Q : X → X → Prop) (o : X) : Prop where
  origin : Origin Q o
  slides : Generation.Slides Q
  four : Four Q
  reversible : Reversible Q (IntrinsicSum Q)
  single : ∀ {x y z w}, IntrinsicSum Q x y z → IntrinsicSum Q x y w → SameRow Q z w
  assoc : ∀ {x y z a b u v}, IntrinsicSum Q x y a → IntrinsicSum Q y z b →
    IntrinsicSum Q a z u → IntrinsicSum Q x b v → SameRow Q u v
  comm : ∀ {x y u v}, IntrinsicSum Q x y u → IntrinsicSum Q y x v → SameRow Q u v
  cancel : ∀ {x y z u v}, IntrinsicSum Q x y u → IntrinsicSum Q x z v →
    SameRow Q u v → SameRow Q y z
  inverse : ∀ x, ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o
  slide : ∀ {x k}, ¬ Origin Q k → Same Q k o x → ∃ M, Slide Q k M ∧ M o x
  agreement : ∀ {T U : X → X → X → Prop} {x y z w},
    ProbeSum Q T → ProbeSum Q U → T x y z → U x y w → SameRow Q z w
  common_inverse : ∀ x, ∃ y, ∀ {T : X → X → X → Prop}, ProbeSum Q T → T x y o ∧ T y x o

theorem sum_laws (p : Spine Q e f o) : SumLaws Q o := by
  have ho : ∃ v, Origin Q v := ⟨o,p.origin⟩
  have rev := Generation.intrinsic_reversible ho p.slides p.four
  have pin {z : X} (s : SameRow Q o z) : z = o :=
    p.pin (fun k h => p.origin k ((s k).mpr h))
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,w⟩ := rev.total y x
    have eq := pin (four_comm p.four p.origin rev.toProbeSum v w)
    exact ⟨y,v,eq ▸ w⟩
  have at_origin {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : T x y o := by
    obtain ⟨z,w⟩ := t.total x y
    exact pin (Generation.intrinsic_single ho p.four v ⟨_,t,w⟩) ▸ w
  refine ⟨p.origin,p.slides,p.four,rev,fun s t => Generation.intrinsic_single ho p.four s t,
    fun a b u v => four_assoc p.four p.origin rev.toProbeSum a b u v,
    fun s t => four_comm p.four p.origin rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho p.four h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun w _ => eq w) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (p.symmetric h))).mp h,
      fun h => (back (fun o => o z (p.symmetric h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide p.four p.origin u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨at_origin t u,at_origin t v⟩⟩

theorem initial_laws (d : MotionCore Q e f o) (g₀ : Gap Q f o) (a : ProbeSum Q A) :
    SumLaws Q o := sum_laws (derived_spine d g₀ a)

theorem SumLaws.read (s : SumLaws Q o) (h : ProbeSum Q A) :
    IntrinsicSum Q x y z ↔ ∃ w, A x y w ∧ SameRow Q w z := by
  constructor
  · intro v
    obtain ⟨w,t⟩ := h.total x y
    exact ⟨w,t,s.single ⟨_,h,t⟩ v⟩
  intro v
  refine ⟨fun a b c => ∃ u, A a b u ∧ SameRow Q u c,⟨?_,?_,?_⟩,v⟩
  · intro a b
    obtain ⟨u,t⟩ := h.total a b
    exact ⟨u,u,t,fun _ => Iff.rfl⟩
  · intro a ha b
    exact ⟨⟨b,(h.zero ha b).1,fun _ => Iff.rfl⟩,⟨b,(h.zero ha b).2,fun _ => Iff.rfl⟩⟩
  rintro k _ _ _ _ _ _ nk l r ⟨_,p,ru⟩ ⟨_,q,rv⟩
  exact link (fun t _ => (ru t).symm) (link (h.compatible nk l r p q) (fun t _ => rv t))

#print axioms SumLaws
#print axioms sum_laws
#print axioms initial_laws
#print axioms SumLaws.read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
