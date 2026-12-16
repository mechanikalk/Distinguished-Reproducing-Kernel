import NativeFactorsForm
import NativeFactorsRigidity
import NativeFactorsSwap

/-! A table is tested on its pivot column. A shared label and agreement on the transverse pencil determine the incidence row, with exact point equality on the zero transverse fibre. -/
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

def Locates (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  ∀ x y z, K x e z → K y e z → Same Q f x y →
    SameRow Q x y ∧ ¬ x≠y ∧ (Same Q f o x → x=y)

def Avoids (Q : X → X → Prop) (f o : X) (K : X → X → X → Prop) :=
  ∀ x, ∃ S, Transport K S ∧
    ∀ t b, Radial Q f t → ImagePoint Q f o t → S t b → ¬ Q x b

def FactorStrip (K : X → X → X → Prop) (e f o : X) :=
  let Q := Touches K o
  UniformRow Q o ∧ Trades Q e f K ∧ Avoids Q f o K ∧ Locates Q e f o K ∧
    CoversColumn K e ∧ (∀ z, Radial Q e z → ∃ x, K x e z) ∧
    ∀ x z, K x e z ↔ DrawFactor Q e f o x e z

def FactorFixed (K : X → X → X → Prop) (e f o : X) :=
  FactorStrip K e f o ∧ Agree K (DrawFactor (Touches K o) e f o)

theorem Avoids.empty (v : Avoids Q f o K) (u : UniformRow Q o) : Origin Q o := by
  obtain ⟨_,m,t⟩ := v o
  obtain ⟨_,g⟩ := m.1 f
  exact fun _ h => t _ _ (.inl rfl) (image_self _ _ _) g (u _ _ h)

variable (h : FactorStrip K e f o)
include h

theorem FactorStrip.origin : Origin (Touches K o) o := h.2.2.1.empty h.1

theorem FactorStrip.column : ColumnTest (Touches K o) e f o := by
  obtain ⟨_,_,_,loc,cover,onto,g⟩ := h
  refine ⟨fun x => (exists_congr fun z => g x z).mp (cover x),
    fun z rz => (exists_congr fun x => g x z).mp (onto _ rz),?_,
    fun x l => .inl ((g x o).mpr l)⟩
  exact fun x y z r s a b =>
    (loc x y z ((g _ _).mpr a) ((g _ _).mpr b) (link (flip r) s)).2.2 r

theorem FactorStrip.low (x : X) (r : Radial (Touches K o) e x) : Same (Touches K o) f o x := by
  obtain ⟨_,s,l,_⟩ := h.2.1.1
  have nf : ¬ Origin (Touches K o) f :=
    fun z => h.column.active h.origin (fun k => k.swap) (((Transport.touches s o).origin l).mpr z)
  obtain ⟨_,a,_,i,_,m,u,v⟩ := h.column.2.1 x r
  refine link ?_ (m.stays v)
  rcases i with rfl|⟨_,g,fix,img⟩
  · exact ident
  exact (g.compare nf fix img).mp (m.stays u)

#print axioms Locates
#print axioms Avoids
#print axioms FactorStrip
#print axioms FactorFixed
#print axioms Avoids.empty
#print axioms FactorStrip.origin
#print axioms FactorStrip.column
#print axioms FactorStrip.low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
