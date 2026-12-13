import NativeRechartDual

/-! Individual contacts on the diagonal may use different exchanges.
The stabilizer of the two marks makes any two such exchanges agree on
incidence rows, so a single saturated relation fixes the diagonal. -/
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


def Trades (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  (∃ S, Transport K S ∧ S e f ∧ S f e) ∧
    ∀ k x t, Corner Q e f k → Radial Q k x → Q x t →
      ∃ S u, Transport K S ∧ S e f ∧ S f e ∧ S t u ∧ Q x u

theorem transport_overlap (d : Transport K D) (m : Transport K M) :
    Transport K (Chain (Reverse D) M) := by
  refine ⟨fun x => ?_,fun y => ?_,?_⟩
  · obtain ⟨z,a⟩ := d.2.1 x
    obtain ⟨y,b⟩ := m.1 z
    exact ⟨y,z,a,b⟩
  · obtain ⟨z,b⟩ := m.2.1 y
    obtain ⟨x,a⟩ := d.1 z
    exact ⟨x,z,a,b⟩
  rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,g⟩ z
  exact (d.2.2 a c z).symm.trans (m.2.2 b g z)

theorem saturate_bridge (sy : ∀ {x y}, Q x y → Q y x) (d : Bridge Q Q D) :
    Bridge Q Q (SaturateRows Q D) := by
  refine ⟨fun x => ?_,fun y => ?_,?_⟩
  · obtain ⟨z,h⟩ := d.left x
    exact ⟨z,z,h,fun _ => Iff.rfl⟩
  · obtain ⟨z,h⟩ := d.right y
    exact ⟨z,y,h,fun _ => Iff.rfl⟩
  rintro _ _ _ _ ⟨_,a,u⟩ ⟨_,b,v⟩
  exact (d.edge a b).trans ((u _).trans
    ⟨fun k => sy ((v _).mp (sy k)),fun k => sy ((v _).mpr (sy k))⟩)

theorem local_swap (sy : ∀ {x y}, Q x y → Q y x)
    (all : ∀ S, Transport K S → Bridge Q Q S)
    (rigid : ∀ S, Transport K S → S e e → S f f → ∀ x y, S x y → SameRow Q x y)
    (tr : Trades Q e f K) : ExchangeAxes Q e f := by
  obtain ⟨⟨D,d,ef,fe⟩,test⟩ := tr
  have b := all D d
  refine ⟨SaturateRows Q D,saturate_bridge sy b,⟨_,ef,fun _ => Iff.rfl⟩,
    ⟨_,fe,fun _ => Iff.rfl⟩,?_⟩
  intro k x ck rx
  have keep {M : X → X → Prop} (m : Transport K M) (r : M e f) (s : M f e)
      {t v : X} (mt : M t v) (hit : Q x t) : Q x v := by
    obtain ⟨_,u,n,h,j,nt,q⟩ := test k x t ck rx hit
    have row := rigid _ (transport_overlap m n) ⟨f,s,j⟩ ⟨e,r,h⟩ v u ⟨t,mt,nt⟩
    exact sy ((row x).mpr (sy q))
  have rev : Transport K (Reverse D) :=
    ⟨d.2.1,d.1,fun a c z => (d.2.2 a c z).symm⟩
  obtain ⟨w,dx⟩ := b.left x
  refine ⟨w,dx,fun t => ?_⟩
  obtain ⟨v,dv⟩ := b.right t
  exact (b.edge dx dv).symm.trans ⟨keep d ef fe dv,keep rev fe ef dv⟩

theorem trades_of_swap (all : ∀ S, Transport K S → Bridge Q Q S)
    (swap : ∃ S, Transport K S ∧ S e f ∧ S f e ∧
      ∀ k x, Corner Q e f k → Radial Q k x → S x x) : Trades Q e f K := by
  obtain ⟨S,m,ef,fe,fix⟩ := swap
  refine ⟨⟨S,m,ef,fe⟩,?_⟩
  intro k x t ck rx hit
  obtain ⟨u,v⟩ := m.1 t
  exact ⟨S,u,m,ef,fe,v,((all S m).edge (fix _ _ ck rx) v).mp hit⟩

#print axioms Trades
#print axioms transport_overlap
#print axioms saturate_bridge
#print axioms local_swap
#print axioms trades_of_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
