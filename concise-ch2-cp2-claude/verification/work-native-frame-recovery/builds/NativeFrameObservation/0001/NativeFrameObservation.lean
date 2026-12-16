import NativeFrameReflection

/-! Two presentations of the observation. Both decoders take only a
table on the carrier. A candidate is tested with two incidence diagrams
and never with a proof of the joint geometry. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

structure Observation (X : Type) where
  edge : X → X → Prop
  constants : X → X → Prop

namespace Observation

def cubic (K : X → X → X → Prop) : Observation X :=
  ⟨KernelEdges K,ConstantRow K⟩

def measured (M : X → X → X → X → Prop) : Observation X :=
  ⟨MeasuredEdges M,fun o e => ∃ x, M x x o e⟩

def Candidate (D : Observation X) (e g : X) :=
  ∃ o, D.constants o e ∧ Plus D.edge e g o e e ∧ Plus D.edge e g e o e

def Read (D : Observation X) (T : X → X → Prop) :=
  ∃ e g, D.Candidate e g ∧ T e g

def Every (D : Observation X) (T : X → X → Prop) :=
  ∀ e g, D.Candidate e g → T e g

structure Based (D : Observation X) (e f i : X) : Prop where
  joint : Three D.edge e f i
  labels : ∀ x y, D.constants x y ↔ Origin D.edge x ∧ y=e

variable {D : Observation X} {K : X → X → X → Prop} {M : X → X → X → X → Prop}

theorem cubic_based (h : RealizesKernel Q e f i K) : (cubic K).Based e f i :=
  ⟨transfer_three h.1 h.read.incidence,fun x y =>
    (h.constant x y).trans (and_congr (h.read.zero x) Iff.rfl)⟩

theorem measured_based (h : RealizesMeasures Q e f i M) (all : AllDiagonals M) :
    (measured M).Based e f i := by
  have r := h.read all
  refine ⟨transfer_three h.1 r.incidence,?_⟩
  intro x y
  apply Iff.trans _ (and_congr (r.zero _) Iff.rfl)
  constructor
  · rintro ⟨u,diag⟩
    exact diagonal_labels h.1 ((h.2 _ _ _ _).mp diag)
  · rintro ⟨ho,rfl⟩
    obtain ⟨d,a,m⟩ := all x
    obtain ⟨hd,rfl⟩ := diagonal_labels h.1 ((h.2 _ _ _ _).mp m)
    exact ⟨x,h.1.ground.2.moves.zero_unique hd ho ▸ m⟩

namespace Based
variable (bse : D.Based e f i)
include bse

theorem candidate (x y : X) : D.Candidate x y ↔ x=e ∧ Auxiliary D.edge e y := by
  constructor
  · rintro ⟨o,co,l,r⟩
    obtain ⟨ho,rfl⟩ := (bse.labels _ _).mp co
    exact ⟨rfl,(auxiliary_checks bse.joint ho).mpr ⟨l,r⟩⟩
  · rintro ⟨rfl,a⟩
    obtain ⟨o,ho⟩ := bse.joint.ground.2.reflection.origin
    exact ⟨o,(bse.labels o _).mpr ⟨ho,rfl⟩,(auxiliary_checks bse.joint ho).mp a⟩

theorem live : D.Candidate e f :=
  (bse.candidate e f).mpr ⟨rfl,base_auxiliary bse.joint⟩

theorem unique {a b j : X} (other : D.Based a b j) :
    a=e ∧ FrameAgreement D.edge e f b ∧ Three D.edge e f j := by
  obtain ⟨eq,aux⟩ := (bse.candidate _ _).mp other.live
  subst a
  exact ⟨rfl,auxiliary_agreement bse.joint aux,exchange_marks other.joint bse.joint⟩

theorem agreement {T : X → X → Prop}
    (fixed : ∀ g, Auxiliary D.edge e g → (T e f ↔ T e g)) :
    (D.Read T ↔ T e f) ∧ (D.Every T ↔ T e f) := by
  have test (x g : X) (c : D.Candidate x g) : T e f ↔ T x g := by
    obtain ⟨rfl,a⟩ := (bse.candidate x g).mp c
    exact fixed g a
  exact ⟨⟨fun ⟨x,g,c,h⟩ => (test _ _ c).mpr h,fun h => ⟨_,_,bse.live,h⟩⟩,
    ⟨fun h => h e f bse.live,fun h _ _ c => (test _ _ c).mp h⟩⟩

theorem interpret {T : X → X → Prop}
    (fixed : ∀ g, FrameAgreement D.edge e f g → (T e f ↔ T e g)) : D.Read T ↔ T e f :=
  (bse.agreement (fun g ag => fixed g (auxiliary_agreement bse.joint ag))).1

theorem consensus {T : X → X → Prop}
    (fixed : ∀ g, FrameAgreement D.edge e f g → (T e f ↔ T e g)) :
    D.Read T ↔ D.Every T :=
  let w := bse.agreement (fun g ag => fixed g (auxiliary_agreement bse.joint ag))
  w.1.trans w.2.symm

#print axioms cubic_based
#print axioms measured_based
#print axioms candidate
#print axioms unique
#print axioms consensus
end Based
end Observation
end Concise.NativeIncidenceDiagram.LocalBook.Profile
