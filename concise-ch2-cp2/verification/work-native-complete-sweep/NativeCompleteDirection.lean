import NativeCompleteMotions

/-! Pairing motions descending from the flag drawing. -/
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

/- A motion of the flag drawing is enough. Its pairing descends to the
   original points before any power is taken. -/
theorem pairing_moves (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    MovesInto Q (Projective.pairing Q e) e := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  intro x
  obtain ⟨w,rfl⟩ := l.onto x
  obtain ⟨y,S,ry,act,wy⟩ := Direction.row_to_axis m.panel (mobile_iff.mp m).2 w
  have b := bridge_of_pair m.panel act
  have lifted : Transport (Table (Projective.pairing Q e) Flag.point) S := by
    refine ⟨b.left,b.right,?_⟩
    intro x y u v xu yv z
    have pair (u v z : Flag Q e f) :
        Table (Projective.pairing Q e) Flag.point u v z ↔
          Pairing (FlagPlane Q e f) (east p) (north p) u v z :=
      (l.projective_pair p (a:=east p) (b:=north p) (c:=center p) rfl rfl rfl a).symm.trans
        (m.panel.pairing_iff _ _ _)
    exact (pair _ _ _).trans ((act.pairing xu yv z).trans (pair _ _ _).symm)
  have t := l.push_transport lifted
  have g : Bridge Q Q (Push Flag.point S) := by
    refine ⟨t.1,t.2.1,?_⟩
    rintro _ _ _ _ ⟨_,_,rfl,rfl,lx⟩ ⟨_,_,rfl,rfl,ly⟩
    exact b.edge lx ly
  have step : Push Flag.point S w.point y.point := ⟨w,y,rfl,rfl,wy⟩
  exact ⟨_,_,t,g,step,l.radial ry,fun _ zy => p.thin (g.flip.same_row step zy)⟩

theorem form_moves_sign (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (s : Bool) : MovesInto Q (Projective.form Q e s) e := by
  intro x
  obtain ⟨D,y,t,rest⟩ := pairing_moves p a c x
  refine ⟨D,y,⟨t.1,t.2.1,?_⟩,rest⟩
  intro x y u v xu yv z
  cases s <;> exact exists_congr fun w => and_congr (t.2.2 xu yv w) Iff.rfl

theorem form_moves (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    MovesInto Q (Projective.form Q e true) e :=
  form_moves_sign p a c true

#print axioms pairing_moves
#print axioms form_moves_sign
#print axioms form_moves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
