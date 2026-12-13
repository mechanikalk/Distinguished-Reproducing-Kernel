import NativeRechartDual

/-! A factor table can be drawn by transporting each incidence comparison to the pivot and then shifting by the pivot. Only the pivot column enters the first test. -/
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

def DrawFactor (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ a M, ImagePoint Q e o a ∧ ReadPair Q e o x y a ∧
    AlongPencil Q f M ∧ M o e ∧ M a z

def ColumnTest (Q : X → X → Prop) (e f o : X) :=
  let H := DrawFactor Q e f o
  (∀ x, ∃ z, H x e z) ∧
  (∀ z, Radial Q e z → ∃ x, H x e z) ∧
  (∀ x y z, Same Q f o x → Same Q f o y → H x e z → H y e z → x=y) ∧
  ∀ x, H x e o → Q x e

theorem ColumnTest.pole (h : ColumnTest Q e f o) (ho : Origin Q o) :
    ∃ x, DrawFactor Q e f o x e o ∧ Q x e :=
  let ⟨x,g⟩ := h.2.1 o (zero_axis ho)
  ⟨x,g,h.2.2.2 _ g⟩

theorem ColumnTest.read (h : ColumnTest Q e f o) (x : X) :
    ∃ a, ImagePoint Q e o a ∧ ReadPair Q e o x e a := by
  obtain ⟨_,a,_,i,r,_⟩ := h.1 x
  exact ⟨a,i,r⟩

theorem ColumnTest.active (h : ColumnTest Q e f o) (ho : Origin Q o)
    (sy : ∀ {x y}, Q x y → Q y x) : ¬ Origin Q e := by
  obtain ⟨_,_,q⟩ := h.pole ho
  exact fun bad => bad _ (sy q)

theorem ColumnTest.low (h : ColumnTest Q e f o) (ho : Origin Q o)
    (sy : ∀ {x y}, Q x y → Q y x) (ax : ExchangeAxes Q e f)
    (x : X) (r : Radial Q e x) : Same Q f o x := by
  obtain ⟨_,s,l,_⟩ := ax
  have nf : ¬ Origin Q f := fun z => h.active ho (fun t => sy t) ((s.origin l).mpr z)
  obtain ⟨_,a,_,i,_,m,u,v⟩ := h.2.1 x r
  refine link ?_ (m.stays v)
  rcases i with rfl|⟨_,g,fix,img⟩
  · exact ident
  exact (g.compare nf fix img).mp (m.stays u)

theorem pivot_probe (sy : ∀ {x y}, Q x y → Q y x) (o : X) (r : Radial Q e a) :
    ReadPair Q e o a e a := by
  refine ⟨r,?_⟩
  intro M u v m _ me mv
  have w (n : ¬ Origin Q a) := (m.compare n me mv).mp ident a (.inl rfl)
  exact ⟨fun t => sy ((w (fun z => z _ t)).mp (sy t)),
    fun t => sy ((w (fun z => z _ t)).mpr (sy t))⟩

theorem ColumnTest.pin (h : ColumnTest Q e f o) (ho : Origin Q o)
    (sy : ∀ {x y}, Q x y → Q y x) (ax : ExchangeAxes Q e f)
    (x a : X) (low : Same Q f o x) (i : ImagePoint Q e o a) (r : ReadPair Q e o x e a) :
    x=a := by
  obtain ⟨_,_,_,_,_,m,u,_⟩ := h.1 o
  obtain ⟨_,v⟩ := m.total a
  exact h.2.2.1 x a _ low (h.low ho (fun t => sy t) ax a r.1)
    ⟨_,_,i,r,m,u,v⟩ ⟨_,_,i,pivot_probe (fun t => sy t) o r.1,m,u,v⟩

#print axioms DrawFactor
#print axioms ColumnTest
#print axioms ColumnTest.pole
#print axioms ColumnTest.read
#print axioms ColumnTest.active
#print axioms ColumnTest.low
#print axioms pivot_probe
#print axioms ColumnTest.pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
