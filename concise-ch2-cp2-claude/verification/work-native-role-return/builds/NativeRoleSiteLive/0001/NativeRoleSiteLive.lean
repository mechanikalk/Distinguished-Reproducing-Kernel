import NativeRoleSiteRead

/-! A single contact or any occupied table included on its kernel edges prevents collapse. A slide supplies transverse silence and the missing unit-section pin. -/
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

theorem WeakSite.collapse (g : WeakSite Q e f o) (he : Origin Q e) (x : X) : x=o := by
  have empty (k : X) : Same Q k o e := fun t _ =>
    ⟨fun h => (g.origin t h).elim,fun h => (he t h).elim⟩
  have eq := g.zero (empty f) (empty e)
  have silent (z : X) : Same Q e o z := by
    obtain ⟨a,az,_,rfl|⟨_,_,v,_,only⟩⟩ := g.read z
    · exact az
    have oa := only o (eq.symm ▸ v)
    exact oa.symm ▸ az
  obtain ⟨_,d,ef,_⟩ := g.exchange
  obtain ⟨u,k⟩ := d.right x
  exact g.zero (slice_silence g.origin d ef k (silent u)) (silent x)

theorem WeakSite.active (g : WeakSite Q e f o) (v : Populated K)
    (inc : ∀ x y, KernelEdges K x y → Q x y) : ¬ Origin Q e := by
  intro he
  obtain ⟨x,y,z,h⟩ := v
  have all := g.collapse he
  have k : K o o o := by
    rw [all x,all y,all z] at h
    exact h
  have row : ConstantRow K o o := fun w => (all w).symm ▸ k
  exact g.origin o (inc _ _ ⟨o,o,k,row⟩)

theorem WeakSite.live (g : WeakSite Q e f o) (_m : Slide Q f M) (_me : M o e)
    (v : Populated K) (inc : ∀ x y, KernelEdges K x y → Q x y) : ¬ Origin Q e :=
  g.active v inc

theorem WeakSite.low (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) (h : ImagePoint Q e o x) : Same Q f o x := by
  obtain ⟨_,d,ef,_⟩ := g.exchange
  have nf : ¬ Origin Q f := fun hf => ne ((d.origin ef).mpr hf)
  rcases h with rfl|⟨_,j,k,l⟩
  · exact ident
  exact (j.compare nf k l).mp (m.along me)

theorem WeakSite.pin (g : WeakSite Q e f o) (m : Slide Q f M) (me : M o e)
    (ne : ¬ Origin Q e) (l : Same Q f o x) (h : Same Q e e x) : x=e := by
  obtain ⟨b,r⟩ := m.onto x
  have bo := g.zero (link l (flip (m.along r))) ((m.compare ne me r).mpr h)
  subst b
  apply g.unit
  intro t
  constructor
  · intro v
    have nt : ¬ Origin Q t := fun z => z x (g.reverse l v)
    exact ((m.compare nt r me).mp ident t (.inl rfl)).mp v
  intro v
  have nt : ¬ Origin Q t := fun z => z e (g.reverse (m.along me) v)
  exact ((m.compare nt r me).mp ident t (.inl rfl)).mpr v

#print axioms WeakSite.collapse
#print axioms WeakSite.active
#print axioms WeakSite.live
#print axioms WeakSite.low
#print axioms WeakSite.pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
