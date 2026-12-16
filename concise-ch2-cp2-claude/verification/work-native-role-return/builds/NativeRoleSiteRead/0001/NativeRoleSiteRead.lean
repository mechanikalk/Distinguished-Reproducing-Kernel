import NativeWholeBook

/-! Read the first pencil by centred motions. Only its unit section needs a motion into the transverse silent class. -/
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

variable {M D : X → X → Prop} {B : X → Prop}

def CentredReading (Q : X → X → Prop) (e o x : X) :=
  ∃ a, Same Q e a x ∧ (Radial Q e x → x=a) ∧
    (a=o ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e a ∧ ∀ b, M e b → b=a)

structure WeakSite (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  reverse : ∀ {x y}, Same Q f o x → Q x y → Q y x
  thin : Thin Q
  exchange : ExchangeAxes Q e f
  zero : ∀ {x}, Same Q f o x → Same Q e o x → x=o
  unit : ∀ {x}, SameRow Q x e → x=e
  read : ∀ x, CentredReading Q e o x
  section : ∀ x, Same Q e e x → ∃ D y, Bridge Q Q D ∧ D x y ∧ Same Q f o y

theorem IncidenceSite.weak_empty (g : IncidenceSite Q e f o) (he : Origin Q e)
    (x : X) : Origin Q x := by
  obtain ⟨_,_,sec,⟨_,u,ef,_⟩,_⟩ := g
  have hf := (u.origin ef).mp he
  exact fun t => sec.2.2 x t (swap_radial (zero_axis he)) (swap_radial (zero_axis hf))

theorem IncidenceSite.centred (g : IncidenceSite Q e f o) (x : X) :
    CentredReading Q e o x := by
  have s := g.2.2.1
  have low (rx : Radial Q e x) : Same Q f o x := fun t rt =>
    ⟨fun k => (g.1 _ k).elim,fun k => (s.2.2 x t rx rt k).elim⟩
  rcases s.1 x with z|⟨D,y,u,v,w,h,only⟩
  · exact ⟨o,z,fun rx => (s.2.1 x (low rx)).1 z,.inl rfl⟩
  obtain ⟨a,b⟩ := u.total e
  have same : Same Q e a x := fun t rt =>
    ⟨fun k => ((u.compare (fun l => g.weak_empty l _ _ k) b w).mp h t rt).mp k,
     fun k => ((u.compare (fun l => g.weak_empty l _ _ k) b w).mp h t rt).mpr k⟩
  refine ⟨a,same,?_,.inr ⟨D,u,v,b,fun z c => only z a c b⟩⟩
  intro rx
  obtain ⟨_,j,ef,_⟩ := g.2.2.2.1
  have ly : Same Q f o y := by
    intro t rt
    refine ⟨fun k => (g.1 t k).elim,?_⟩
    intro k
    have nf : ¬ Origin Q f := fun hf => g.weak_empty ((j.origin ef).mpr hf) y t k
    exact ((u.compare nf v w).mpr (low rx) _ rt).mpr k
  obtain rfl := (s.2.1 y ly).2 h
  exact only _ _ w b

theorem IncidenceSite.weakSite (g : IncidenceSite Q e f o) : WeakSite Q e f o := by
  obtain ⟨ho,rev,sec,ax,move⟩ := id g
  have weak (x : X) (rx : Radial Q e x) : Same Q f o x := fun t rt =>
    ⟨fun k => (ho t k).elim,fun k => (sec.2.2 x t rx rt k).elim⟩
  have into : MovesInto Q (fun _ _ _ => True) e := by
    intro x
    obtain ⟨_,_,d,h⟩ := move x
    exact ⟨_,_,⟨d.left,d.right,fun _ _ _ => Iff.rfl⟩,d,h⟩
  refine ⟨ho,?_,motion_thin ho sec ax into,ax,fun h => (sec.2.1 _ h).1,?_,g.centred,?_⟩
  · intro x y _ h
    obtain ⟨_,_,d,l,r,_⟩ := move x
    obtain ⟨_,k⟩ := d.left y
    exact (d.edge k l).mpr (rev _ _ r ((d.edge l k).mp h))
  · intro x r
    exact (sec.2.1 x (link (weak _ (.inl rfl)) (fun t _ => (r t).symm))).2
      (fun t _ => (r t).symm)
  · intro x _
    obtain ⟨_,_,d,l,r,_⟩ := move x
    exact ⟨_,_,d,l,weak _ r⟩

#print axioms CentredReading
#print axioms WeakSite
#print axioms IncidenceSite.weak_empty
#print axioms IncidenceSite.centred
#print axioms IncidenceSite.weakSite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
