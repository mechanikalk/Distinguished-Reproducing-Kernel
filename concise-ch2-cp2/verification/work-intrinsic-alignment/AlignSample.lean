import AlignBase

/- A common code can be read at paired marks even if there is no
   function selecting its representatives on either plane. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)

theorem Approx.of_tends (h : Three Q e f i) (k : Three R l m j') {C : Nat → GaussianCode}
    (u : Flow.Tends Q e f i C x) (v : Flow.Tends R l m j' C p) :
    Approx Q e f i R l m j' x p := by
  obtain ⟨U,_,iu⟩ := Flow.trace_of_stream h C
  obtain ⟨V,_,iv⟩ := Flow.trace_of_stream k C
  refine ⟨U,V,(Flow.Indexed.end_iff h iu x).mpr u,(Flow.Indexed.end_iff k iv p).mpr v,?_⟩
  intro n a b na nb
  obtain ⟨s,ea⟩ := encode h (C n)
  obtain ⟨t,eb⟩ := encode k (C n)
  exact ⟨s,t,(iu na _).mpr ea,(iv nb _).mpr eb,(common_iff_code h k).mpr ⟨_,ea,eb⟩⟩

theorem Approx.of_shared (h : Three Q e f i) (k : Three R l m j')
    (g : SharedEndpoint Q e f i R l m j' x p) : Approx Q e f i R l m j' x p := by
  obtain ⟨_,u,v,_⟩ := g
  exact Approx.of_tends h k u v

theorem Approx.sample (g : Approx Q e f i R l m j' x p)
    (h : Three Q e f i) (k : Three R l m j')
    (ht : Flow.Positive Q e y) (hs : Flow.Positive R l q) :
    ∃ u v, Profile.Common Q e f i R l m j' u v ∧ Flow.Ball Q e u x y ∧ Flow.Ball R l v p q := by
  obtain ⟨_,_,hx,hp,sample⟩ := g
  obtain ⟨j,mj,tail⟩ := hx _ ht
  obtain ⟨r,mr,other⟩ := hp _ hs
  obtain ⟨n,jn⟩ := (Flow.mark_iff_numeral h j).mp mj
  obtain ⟨d,rd⟩ := (Flow.mark_iff_numeral k r).mp mr
  obtain ⟨a,na⟩ := CodeDraw.number h (n+d)
  obtain ⟨b,nb⟩ := CodeDraw.number k (n+d)
  obtain ⟨u,v,hu,hv,c⟩ := sample (n+d) a b na nb
  exact ⟨u,v,c,tail _ (Seed.numeral_mark h na) ((Flow.later_iff h jn na).mpr
    (Nat.le_add_right _ _)) _ hu,other _ (Seed.numeral_mark k nb)
    ((Flow.later_iff k rd nb).mpr (Nat.le_add_left _ _)) _ hv⟩

#print axioms Approx.of_tends
#print axioms Approx.of_shared
#print axioms Approx.sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
