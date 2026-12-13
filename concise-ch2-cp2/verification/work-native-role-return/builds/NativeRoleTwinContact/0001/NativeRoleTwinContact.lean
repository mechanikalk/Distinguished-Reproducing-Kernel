import NativeRoleTwinPair

/-! The original contact asks for an actual bijective relabelling. All contacts already hold for the twin correspondence. Only a simultaneous representative fixing the second mark remains. -/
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


variable {M N D : X → X → Prop}

def TwinRepresentative (Q : X → X → Prop) (e f : X) :=
  ∃ g : X → X, (∀ {x y}, g x = g y → x=y) ∧ (∀ y, ∃ x, g x=y) ∧
    g f=f ∧ ∀ x, Twin Q e f x (g x)

theorem twin_contacts (p : Spine Q e f o) (a : Anchor Q e)
    (r : Radial Q e x) (n : ¬ Origin Q x) (t : Twin Q e f x y) :
    ∃ M b v, Generation.Parallel Q M ∧ (∃ z, Origin Q z ∧ M z z) ∧
      M e b ∧ M y v ∧ Q b x ∧ Q e v := by
  obtain ⟨_,_,_,m,fix,u,v,rest⟩ := axial_contact p a (t.axis p r) n
  exact ⟨_,_,_,m,⟨_,p.origin,fix⟩,u,v,rest⟩

theorem contact_to_twin (p : Spine Q e f o) (a : Anchor Q e) (b : OrbitPlane.Contact Q e f) :
    TwinRepresentative Q e f := by
  obtain ⟨r,re,rf,test⟩ := p.contact_mirror a b
  have image {x} (rx : Radial Q e x) : Adjoint Q e f x (r.send x) :=
    (conjugate_iff p a).mp ⟨rx,re ▸ (r.radial e x).mp rx,fun w rw => test x w rx rw⟩
  refine ⟨r.send,r.inj,r.onto,rf,?_⟩
  intro x
  obtain ⟨u,v,h⟩ := p.cover x
  have k := (r.grid e f u v x).mp h
  rw [re,rf] at k
  exact ⟨_,_,_,_,h,k,image h.1,image h.2.1⟩

theorem contact_representative (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    OrbitPlane.Contact Q e f ↔ TwinRepresentative Q e f := by
  refine ⟨contact_to_twin p a,?_⟩
  rintro ⟨g,inj,onto,gf,m⟩
  let r : Relabel Q Q := ⟨g,inj,onto,fun x y => (m x).respects p c (m y)⟩
  have ge : g e=e := adjoint_unique p ((m e).axis p (.inl rfl)) (adjoint_unit p)
  exact ⟨r,ge,gf,fun x rx nx => twin_contacts p a rx nx (m x)⟩

theorem SharedEdge.contact_iff (g : SharedEdge Q e f o) :
    OrbitPlane.Contact Q e f ↔ TwinRepresentative Q e f := by
  have d := single_contact_iff.mp g
  have h := d.1.geometry
  exact contact_representative h.spine h.anchor ((dilation_abelian h.spine h.anchor).mp d.2)

theorem SharedEdge.contact_graph (g : SharedEdge Q e f o) :
    Bridge Q Q (Twin Q e f) ∧ Twin Q e f e e ∧ Twin Q e f f f ∧
    (∀ x y z, Twin Q e f x y → Twin Q e f x z → SameRow Q y z) ∧
    ∀ x y, Radial Q e x → ¬ Origin Q x → Twin Q e f x y →
      ∃ M b v, Generation.Parallel Q M ∧ (∃ z, Origin Q z ∧ M z z) ∧
        M e b ∧ M y v ∧ Q b x ∧ Q e v := by
  have d := single_contact_iff.mp g
  have h := d.1.geometry
  obtain ⟨b,de,df,_⟩ :=
    twin_unit_probes h.spine ((dilation_abelian h.spine h.anchor).mp d.2)
  exact ⟨b,de,df,fun _ _ _ l r => l.same h.spine r,
    fun _ _ => twin_contacts h.spine h.anchor⟩

#print axioms TwinRepresentative
#print axioms twin_contacts
#print axioms contact_to_twin
#print axioms contact_representative
#print axioms SharedEdge.contact_iff
#print axioms SharedEdge.contact_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
