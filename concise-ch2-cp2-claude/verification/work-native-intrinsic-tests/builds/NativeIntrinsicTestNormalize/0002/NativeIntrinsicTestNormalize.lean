import NativeGraphDual

/-! Resolve every row by testing separation only on the zero and unit sections, transporting the latter to all other sections by centred parallels. -/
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

def SectionMotion (Q : X → X → Prop) (e o x : X) :=
  ∃ M y, Generation.Parallel Q M ∧ M o o ∧ M y x ∧ Same Q e e y ∧
    ∀ a b, M e a → M e b → a=b

def TwoSections (Q : X → X → Prop) (e f o : X) :=
  (∀ x, Same Q e o x ∨ SectionMotion Q e o x) ∧
  (∀ x, Same Q f o x → (Same Q e o x → x=o) ∧ (Same Q e e x → x=e)) ∧
    ∀ x y, Radial Q e x → Radial Q f y → ¬ Q x y

theorem two_sections (p : Spine Q e f o) : TwoSections Q e f o := by
  refine ⟨?_,?_,fun x y rx ry k => p.origin _ (((p.low x).mp rx y ry).mpr k)⟩
  · intro x
    obtain ⟨a,ra,ax⟩ := p.read x
    rcases p.split ra with ha|na
    · exact .inl (p.pin ha ▸ ax)
    obtain ⟨_,m,mo,ma⟩ := p.normalize ra na
    obtain ⟨_,my⟩ := m.onto x
    refine .inr ⟨_,_,m,mo,my,(m.compare p.unit ma my).mpr ax,?_⟩
    intro b c mb mc
    exact p.axis_unique (p.parallel_axis m mo (.inl rfl) mb)
      (p.parallel_axis m mo (.inl rfl) mc) ((m.compare p.unit mb mc).mp ident)
  intro x q
  have r := (p.low x).mpr q
  exact ⟨fun s => p.silent r s,fun s => p.axis_unique r (.inl rfl) (flip s)⟩

variable (ho : Origin Q o) (ne : ¬ Origin Q e) (nf : ¬ Origin Q f)
    (sec : TwoSections Q e f o)
include ne nf sec

theorem section_pin (x : X) :
    ∃ a, ImagePoint Q e o a ∧ Same Q e a x ∧ ∀ z, Same Q f o z → Same Q e z x → z=a := by
  rcases sec.1 x with same|⟨M,y,m,mo,my,ey,unique⟩
  · exact ⟨o,.inl rfl,same,fun z q zx => (sec.2.1 z q).1 (link same (flip zx))⟩
  obtain ⟨a,ma⟩ := m.total e
  have ax := (m.compare ne ma my).mp ey
  refine ⟨a,.inr ⟨_,m,mo,ma⟩,ax,?_⟩
  intro z q zx
  obtain ⟨u,mu⟩ := m.onto z
  have eq := (sec.2.1 _ ((m.compare nf mo mu).mpr q)).2
    ((m.compare ne ma mu).mpr (link ax (flip zx)))
  exact unique _ _ (eq ▸ mu) ma

include ho in
theorem section_resolve (ax : ExchangeAxes Q e f) : Resolve Q e f o := by
  have reach {x} (rx : Radial Q e x) : ImagePoint Q e o x := by
    obtain ⟨a,i,_,pin⟩ := section_pin ne nf sec x
    have low : Same Q f o x := fun t rt =>
      ⟨fun k => (ho _ k).elim,fun k => (sec.2.2 x t rx rt k).elim⟩
    exact (pin x low ident).symm ▸ i
  have one (x) (hx : Origin Q x) : x=o := by
    have empty (a : X) : Same Q a o x := fun t _ =>
      ⟨fun k => (ho _ k).elim,fun k => (hx _ k).elim⟩
    exact (sec.2.1 _ (empty f)).1 (empty e)
  obtain ⟨_,d,ef,_⟩ := ax
  obtain ⟨_,do'⟩ := d.left o
  have fix := one _ ((d.origin do').mp ho) ▸ do'
  intro x
  obtain ⟨a,i,r,pin⟩ := section_pin ne nf sec x
  refine ⟨a,i,r,fun z q => pin z ?_⟩
  intro t rt
  obtain ⟨_,b,_,u⟩ := d.flip.ray ef rt
  exact ⟨fun k => (ho _ k).elim,fun k => (q _ rt (image_under d ef fix b (reach u) one ho) k).elim⟩

#print axioms SectionMotion
#print axioms TwoSections
#print axioms two_sections
#print axioms section_pin
#print axioms section_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
