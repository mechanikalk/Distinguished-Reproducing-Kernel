import NativeStateSymmetryDual

/-! One coincidence away from the origin determines the complete action of an origin-fixing parallel on rows. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Meets (Q M N : X → X → Prop) :=
  ∃ x u v, ¬ Origin Q x ∧ M x u ∧ N x v ∧ SameRow Q u v

theorem meet_value (p : Spine Q e f o) (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (mo : M o o) (no : N o o) (h : Meets Q M N) (ma : M e a) (nb : N e b) : a=b := by
  obtain ⟨x,u,v,hx,xu,xv,s⟩ := h
  have ra := p.parallel_axis m mo (.inl rfl) ma
  have rb := p.parallel_axis n no (.inl rfl) nb
  rcases axis_split p ra rb with ab|ne
  · exact ab
  apply False.elim
  apply hx
  intro y hit
  obtain ⟨t,rt,g,_⟩ := pair_value p x y
  have nz : ¬ Origin Q t := fun ht => ht _ (p.symmetric ((pair_hit p g).mp hit))
  obtain ⟨c,ac⟩ := p.product ra rt
  obtain ⟨d,bd⟩ := p.product rb rt
  have l := pair_left p m mo ma xu g ac
  have r := pair_left p n no nb xv g bd
  have eq := pair_unique p (y:=y) (x:=v) ⟨l.1,fun k w z => (l.2 k w z).trans (s w)⟩ r
  exact ne (p.cancel_right nz (eq ▸ ac) bd)

theorem meet_all (p : Spine Q e f o) (m : Generation.Parallel Q M) (n : Generation.Parallel Q N)
    (mo : M o o) (no : N o o) (h : Meets Q M N) {x y z : X} (mx : M x y) (nx : N x z) :
    SameRow Q y z := by
  obtain ⟨_,ma⟩ := m.total e
  obtain ⟨_,nb⟩ := n.total e
  obtain rfl := meet_value p m n mo no h ma nb
  exact parallel_rows p m n mo no ma nb mx nx

#print axioms Meets
#print axioms meet_value
#print axioms meet_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
