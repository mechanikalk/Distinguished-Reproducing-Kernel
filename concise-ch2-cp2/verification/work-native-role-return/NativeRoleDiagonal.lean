import NativeRoleSingle

/-! An arbitrary stopping set can be eliminated. The diagonal of the result gives precisely the clocks used to generate its entries. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def Subtable (K L : X → X → X → Prop) := ∀ x y z, K x y z → L x y z

def DiagonalClosed (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  Expansion Q K e f o (K e e) ∧ Recognized K Q

def HasReturn (Q : X → X → Prop) (K : X → X → X → Prop) (e f o : X) :=
  ∃ t, K e e t ∧ TableReturnTo Q K e f o t

theorem Expansion.selected (g : Expansion Q K e f o B) (r : Recognized K Q)
    (t : X) : K e e t → B t := by
  intro k
  obtain ⟨_,_,_,l,stop,u,run⟩ := (g.2.2.2 e e t).mp k
  have eq := entry_unique g.spine u l
  obtain rfl := eq
  exact (run.same_factors g.spine (g.recognized_iff.mp r)).symm ▸ stop

theorem Expansion.rebuild (g : Expansion Q K e f o B) (r : Recognized K Q) :
    DiagonalClosed Q K e f o := by
  refine ⟨⟨g.1,g.2.1,g.2.2.1,?_⟩,r⟩
  intro x y z
  apply (g.2.2.2 x y z).trans
  constructor
  · rintro ⟨h,t,b,tick,stop,entry,path⟩
    have live := g.positive tick stop path
    exact ⟨h,t,b,tick,(g.2.2.2 e e t).mpr ⟨h,t,h,tick,stop,tick,live.diagonal⟩,entry,path⟩
  rintro ⟨h,t,b,tick,self,entry,path⟩
  exact ⟨h,t,b,tick,g.selected r t self,entry,path⟩

theorem expansion_diagonal_iff :
    (∃ B, Expansion Q K e f o B ∧ Recognized K Q) ↔ DiagonalClosed Q K e f o :=
  ⟨fun ⟨_,g,r⟩ => g.rebuild r,fun g => ⟨_,g⟩⟩

theorem DiagonalClosed.tests (g : DiagonalClosed Q K e f o) : DualTests Q e f o :=
  g.1.tests_iff.mp g.2

theorem DiagonalClosed.order (g : DiagonalClosed Q K e f o) : Abelian Q e f :=
  g.1.recognized_iff.mp g.2

theorem DiagonalClosed.clock (g : DiagonalClosed Q K e f o)
    (two : Plus Q e f e e h) (k : K e e t) : PositiveTrack Q e f o h t := by
  have p := g.1.spine
  have tick := (shift_entry p e e h).mpr (p.unit_form two)
  obtain ⟨b,u,v,init,s,row,path⟩ := (g.1.2.2.2 e e t).mp k
  have first := entry_unique p init tick
  have second := entry_unique p row tick
  subst b v
  have eq := path.same_factors p g.order
  subst u
  exact g.1.positive tick s path

theorem DiagonalClosed.read (g : DiagonalClosed Q K e f o)
    (two : Plus Q e f e e h) (x y z : X) :
    K x y z ↔ ∃ t, K e e t ∧ AtClock Q e f o h t x y z :=
  (g.1.2.2.2 x y z).trans (evolve_clock g.1.spine g.1.contact two x y z)

theorem DiagonalClosed.subset (g : DiagonalClosed Q K e f o) (v : DiagonalClosed Q L e f o) :
    Subtable K L ↔ ∀ t, K e e t → L e e t := by
  refine ⟨fun k => k e e,fun k x y z entry => ?_⟩
  obtain ⟨h,t,b,d,s,a,r⟩ := (g.1.2.2.2 x y z).mp entry
  exact (v.1.2.2.2 x y z).mpr ⟨h,t,b,d,k t s,a,r⟩

theorem DiagonalClosed.extensional (g : DiagonalClosed Q K e f o) (v : DiagonalClosed Q L e f o) :
    Agree K L ↔ ∀ t, K e e t ↔ L e e t :=
  ⟨fun k => k e e,fun k x y z =>
    ⟨(g.subset v).mpr (fun t => (k t).mp) x y z,(v.subset g).mpr (fun t => (k t).mpr) x y z⟩⟩

#print axioms Subtable
#print axioms DiagonalClosed
#print axioms HasReturn
#print axioms Expansion.selected
#print axioms Expansion.rebuild
#print axioms expansion_diagonal_iff
#print axioms DiagonalClosed.tests
#print axioms DiagonalClosed.order
#print axioms DiagonalClosed.clock
#print axioms DiagonalClosed.read
#print axioms DiagonalClosed.subset
#print axioms DiagonalClosed.extensional
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
