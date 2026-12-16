import NativeFrameProjective
import NativeFrameExtract

/-! All external frame parameters disappear from the recognition
statements. The geometric test is existential and is still required.
Exact reproduction by the measurement decoder forces every diagonal
to be present, because the input and decoded edge relations coincide. -/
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

variable {K : X → X → X → Prop} {M : X → X → X → X → Prop} {S : X → X → Prop}

namespace Observation
variable {D : Observation X}

def Certified (D : Observation X) :=
  ∃ e f i, (∀ x y, D.constants x y ↔ Origin D.edge x ∧ y=e) ∧
    SupportedReport D.edge e f i

theorem certified_iff : D.Certified ↔ ∃ e f i, D.Based e f i :=
  ⟨fun ⟨e,f,i,c,r⟩ => ⟨e,f,i,supported_report.mpr r,c⟩,
   fun ⟨e,f,i,b⟩ => ⟨e,f,i,b.labels,supported_report.mp b.joint⟩⟩

def ReproducesKernel (K : X → X → X → Prop) :=
  (cubic K).Certified ∧ ∀ x y z, K x y z ↔ (cubic K).kernel true x y z

def ReproducesMeasures (M : X → X → X → X → Prop) :=
  (measured M).Certified ∧ ∀ x y q t, M x y q t ↔ (measured M).metric true x y q t

theorem recognize_kernel :
    ReproducesKernel K ↔ ∃ Q e f i, RealizesKernel Q e f i K := by
  constructor
  · rintro ⟨c,eq⟩
    obtain ⟨e,f,i,b⟩ := certified_iff.mp c
    exact ⟨_,e,f,i,b.joint,fun x y z => (eq _ _ _).trans ((decoded_self b).kernel true x y z)⟩
  · rintro ⟨_,e,f,i,h⟩
    exact ⟨certified_iff.mpr ⟨e,f,i,cubic_based h⟩,
      fun x y z => (h.2 _ _ _).trans ((cubic_decoded h).kernel true x y z).symm⟩

theorem recognize_measures :
    ReproducesMeasures M ↔ AllDiagonals M ∧ ∃ Q e f i, RealizesMeasures Q e f i M := by
  constructor
  · rintro ⟨c,eq⟩
    obtain ⟨e,f,i,b⟩ := certified_iff.mp c
    have h : RealizesMeasures (MeasuredEdges M) e f i M :=
      ⟨b.joint,fun x y q t => (eq _ _ _ _).trans ((decoded_self b).metric true x y q t)⟩
    have all := (measurement_return h.1).mp (fun x y =>
      exists_congr fun q => exists_congr fun t => exists_congr fun a =>
        and_congr (h.2 x y q t) (h.2 x x t a))
    refine ⟨?_,_,e,f,i,h⟩
    intro x
    obtain ⟨q,t,d⟩ := all x
    exact ⟨q,t,(h.2 _ _ _ _).mpr d⟩
  · rintro ⟨all,_,e,f,i,h⟩
    exact ⟨certified_iff.mpr ⟨e,f,i,measured_based h all⟩,
      fun x y q t => (h.2 _ _ _ _).trans ((measured_decoded h all).metric true x y q t).symm⟩

/-- An entire accepted book can be read in the selected orientation
using the same table, without naming an orientation in advance. -/
def Oriented (D : Observation X) (S : X → X → Prop) :=
  ∃ e f j, D.Candidate e f ∧ S e j ∧ (∀ x, S e x → x=j) ∧
    (∀ x y, S x y ↔ D.phase j x y) ∧ SupportedReport D.edge e f j

theorem oriented (c : D.Certified) (S : X → X → Prop) :
    D.selected S ↔ D.Oriented S := by
  obtain ⟨e,f,i,b⟩ := certified_iff.mp c
  have d := decoded_self b
  constructor
  · intro s
    obtain ⟨j,m,u,v,r⟩ := (select_and_recover ⟨i,b.joint⟩).mp ((d.selected _).mp s)
    exact ⟨e,f,j,b.live,m,u,fun x y => (v x y).trans (d.phase j x y).symm,r⟩
  · rintro ⟨a,g,j,cand,_,_,graph,r⟩
    obtain ⟨rfl,_⟩ := (b.candidate _ _).mp cand
    have b' : D.Based e g j := ⟨supported_report.mpr r,b.labels⟩
    have k := decoded_self b'
    exact (k.selected _).mpr (PresentsPhase.selected
      (fun x y => (graph x y).trans (k.phase j x y)) b'.joint)

theorem table_recovery (c : ReproducesKernel K) (S : X → X → Prop) :
    TableSelected K S ↔ (cubic K).Oriented S := by
  obtain ⟨_,_,_,_,h⟩ := recognize_kernel.mp c
  exact (h.selected S).trans (((cubic_decoded h).selected _).symm.trans (oriented c.1 S))

/-- Interpolation can also be performed directly on raw observations. -/
def interpolated (K : X → X → X → Prop) (x y t : X) :=
  let D := cubic K
  ∃ z w l, Samples D.edge K x y z w l ∧ D.Read (fun e f => Fits D.edge e f t z w l)

theorem interpolate (c : ReproducesKernel K) (x y t : X) :
    interpolated K x y t ↔ (cubic K).pairing x y t := by
  obtain ⟨e,f,i,b⟩ := certified_iff.mp c.1
  have d := decoded_self b
  have h : RealizesKernel (cubic K).edge e f i K :=
    ⟨b.joint,fun x y z => (c.2 _ _ _).trans (d.kernel true x y z)⟩
  apply Iff.trans _ (d.pairing x y t).symm
  constructor
  · rintro ⟨z,w,l,samp,read⟩
    apply (h.extract samp t).mp
    refine (b.interpret (T:=fun e f => Fits (cubic K).edge e f t z w l) ?_).mp read
    intro g a
    have probe (x y : X) : CubicProbe (cubic K).edge e f x y ↔
        CubicProbe (cubic K).edge e g x y :=
      exists_congr fun u => and_congr (a.plus e x u) (a.power u 3 y)
    exact exists_congr fun u => exists_congr fun v => and_congr (a.opposite t u)
      (and_congr (a.plus t t v) (and_congr (probe t z) (and_congr (probe u w) (probe v l))))
  · intro pair
    obtain ⟨_,_,_,samp⟩ := samples_exist h x y
    exact ⟨_,_,_,samp,e,f,b.live,h.fit samp pair⟩

#print axioms recognize_kernel
#print axioms recognize_measures
#print axioms table_recovery
#print axioms interpolate
end Observation
end Concise.NativeIncidenceDiagram.LocalBook.Profile
