import NativePolarTransportSingle

/-! Both partners have the same compact measurements and label-preserving motions. Their pole tests distinguish them. Each measurement reconstructs the ordered pair. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

structure Closure (K L : X → X → X → Prop) (e f o : X) : Prop where
  localRules : LocalSpine (KernelEdges K) e f o
  normal : Normalized (KernelEdges K) e f o
  commutes : Central (KernelEdges K) e o
  area : UniformArea (KernelEdges K) e f K
  survey : Survey (KernelEdges K) e f K true
  unit : ∀ x, (∃ w, ConstantRow K w x) ↔ x=e
  sign : ¬ Pole K ∧ Pole L
  edges : Equivalent (KernelEdges K) (TableEdges K) ∧ Equivalent (KernelEdges K) (TableEdges L)
  actions : ∀ S, TableAction K S ↔ TableAction L S
  transports : ∀ S, Transport K S ↔ Transport L S
  different : ¬ Agree K L
  first : FromOne K L (ReadQ K) e f o ∧ FromOne K L (ReadS K) e f o
  second : FromOne K L (ReadQ L) e f o ∧ FromOne K L (ReadS L) e f o
  drawn : FromOne K L (AreaQuadrance (KernelEdges K) e f true) e f o ∧
    FromOne K L (AreaSpread (KernelEdges K) e f true) e f o
  recover : ∀ A, Flow.Channel (KernelEdges K) e A → FromOne K L A e f o

theorem Partners.closure (h : Partners K L e f o) : Closure K L e f o := by
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp h
  obtain ⟨q,t,u,v,r⟩ := h.read
  exact ⟨p.local_spine,normalized p a,(central_iff p).mpr c,agrees_uniform p a c k,
    (survey_iff_direct p a c true).mpr k,read_unit p a c true k,
    ⟨fun s => Bool.noConfusion ((read_sign p a c true k).mp s),(read_sign p a c false l).mpr rfl⟩,
    ⟨fun x y => (table_edges p a c true x y).trans (k.table x y).symm,
      fun x y => (table_edges p a c false x y).trans (l.table x y).symm⟩,
    h.actions,h.transports,h.separate,⟨q,t⟩,⟨u,v⟩,r,fun _ => h.single⟩

theorem from_one_iff : FromOne K L (ReadQ K) e f o ↔ Partners K L e f o := by
  refine ⟨fun s => ?_,fun h => h.read.1⟩
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp s.repeatPair
  exact regenerate p a c (fun x y z => (s.compact x y z).trans (k x y z))
    (fun x y z => (s.reciprocal x y z).trans (l x y z))

theorem closure_iff : Closure K L e f o ↔ Partners K L e f o :=
  ⟨fun s => from_one_iff.mp s.first.1,Partners.closure⟩

theorem bootstrap : Datum K e f o ↔
    ∃ L, Closure K L e f o ∧ ∀ B, Closure K B e f o → Agree B L := by
  constructor
  · intro h
    obtain ⟨r,g⟩ := h.partner
    exact ⟨_,r.closure,fun _ t => g _ (closure_iff.mp t)⟩
  · rintro ⟨_,h,_⟩
    exact (closure_iff.mp h).1

theorem symmetry_limit (h : Datum K e f o) :
    ∃ L, ¬ Agree K L ∧ (∀ S, Transport K S ↔ Transport L S) ∧
      (∀ S, TableAction K S ↔ TableAction L S) ∧
      Agree (ReadQ K) (ReadQ L) ∧ Agree (ReadS K) (ReadS L) := by
  have r := h.partner.1
  obtain ⟨p,a,c,k,l⟩ := partners_iff.mp r
  obtain ⟨q,s⟩ := read_both p a c true k
  obtain ⟨u,v⟩ := read_both p a c false l
  exact ⟨_,r.separate,r.transports,r.actions,
    fun x y z => (q x y z).trans (u x y z).symm,fun x y z => (s x y z).trans (v x y z).symm⟩

#print axioms Closure
#print axioms Partners.closure
#print axioms from_one_iff
#print axioms closure_iff
#print axioms bootstrap
#print axioms symmetry_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
