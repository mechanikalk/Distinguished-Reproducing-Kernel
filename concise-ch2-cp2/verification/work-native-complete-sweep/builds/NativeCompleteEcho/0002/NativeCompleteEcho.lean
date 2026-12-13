import NativeCompleteContact
import NativeCompleteStable

/-! The map copies its output to each column named by the same origin row. This only has an effect before uniqueness of that row has been proved. -/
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

def Echo (K : X → X → X → Prop) (e f o : X) (x y z : X) :=
  ∃ u, Regenerate K e f o x u z ∧ (u=y ∨ (ConstantRow K o u ∧ ConstantRow K o y))

def EchoFixed (K : X → X → X → Prop) (e f o : X) :=
  BareSite K e f o ∧ Populated K ∧ Agree K (Echo K e f o)

theorem EchoFixed.keeps (g : EchoFixed K e f o) :
    KeepsOutput K e f o (Exhaustion (KernelEdges K) e f o) := by
  obtain ⟨site,⟨x,y,z,v⟩,eq⟩ := g
  obtain ⟨u,l,_⟩ := (eq x y z).mp v
  exact ⟨site,⟨x,u,z,l⟩,fun x y z r => (eq x y z).mpr ⟨_,r,.inl rfl⟩⟩

theorem EchoFixed.sends (g : EchoFixed K e f o) :
    SendsToRow K e f o (Exhaustion (KernelEdges K) e f o) :=
  fun x _ v z k r s => (g.2.2 x v z).mpr ⟨_,k,.inr ⟨r,s⟩⟩

theorem EchoFixed.tests (g : EchoFixed K e f o) : DualTests (KernelEdges K) e f o :=
  g.keeps.tests g.sends

theorem EchoFixed.unit (g : EchoFixed K e f o) (v : X) : ConstantRow K o v ↔ v=e := by
  have p := g.keeps.spine
  have c : Abelian (KernelEdges K) e f := panel_abelian p (g.keeps.contact g.sends).2
  constructor
  · intro row
    obtain ⟨y,⟨_,_,b,_,_,m,r⟩,_⟩ := (g.2.2 o o v).mp (row o)
    obtain ⟨_,_,_,one⟩ := form_value p true o y
    have eq := (one b ((shift_entry p o y b).mp m)).trans (one e (p.origin_form y)).symm
    exact (show PanelTrack (KernelEdges K) e f o e _ v _ from eq ▸ r).unit_factor p c
  intro hv
  subst v
  obtain ⟨_,_,_,h,t,_,k,s,_,r⟩ := g.keeps.2.1
  have w := g.keeps.positive k s r
  have stay := panel_left p (p.unit_left (show Radial (KernelEdges K) e e from .inl rfl))
  exact fun y => g.keeps.2.2 o y e
    ⟨h,t,e,k,s,(shift_entry p o y e).mpr (p.origin_form y),w.loops stay stay⟩

theorem echo_restrict (u : ∀ v, ConstantRow K o v ↔ v=e) :
    Agree (Echo K e f o) (Regenerate K e f o) := by
  intro x y z
  refine ⟨?_,fun l => ⟨_,l,.inl rfl⟩⟩
  rintro ⟨a,h,r⟩
  have same : a=y := r.elim id (fun s => ((u _).mp s.1).trans ((u _).mp s.2).symm)
  exact same ▸ h

theorem regenerate_renew (p : Spine (KernelEdges K) e f o) (a : Anchor (KernelEdges K) e) :
    Agree (Regenerate K e f o) (Reapply K e f o) := by
  have entry (x y z : X) := (shift_entry p x y z).trans (row_factor p a x y z).symm
  intro x y z
  constructor
  · rintro ⟨h,t,b,k,s,v,r⟩
    exact ⟨h,t,(entry _ _ _).mp k,s,b,(entry _ _ _).mp v,r⟩
  rintro ⟨h,t,k,s,b,v,r⟩
  exact ⟨h,t,b,(entry _ _ _).mpr k,s,(entry _ _ _).mpr v,r⟩

#print axioms Echo
#print axioms EchoFixed
#print axioms EchoFixed.keeps
#print axioms EchoFixed.sends
#print axioms EchoFixed.tests
#print axioms EchoFixed.unit
#print axioms echo_restrict
#print axioms regenerate_renew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
