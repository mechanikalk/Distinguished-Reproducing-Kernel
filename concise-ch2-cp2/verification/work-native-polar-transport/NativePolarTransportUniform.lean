import NativePolarTransportSigned
import NativePolarTransportNormalize

/-! Unit areas in a single column and one reference pair everywhere imply the law for every unit area. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}
variable (p : Spine Q e f o)
include p

theorem unit_response (a : Anchor Q e) (c : Abelian Q e f)
    (vol : Volume Q e f x y z) (ar : Area Q e f u v e) : Response Q e f x y u v z := by
  have l := flag_lift p
  have d := flag_drawing p a c
  have m := (planar_iff.mp d.plane).mobile d.spine.origin
  intro r s w g h out
  obtain ⟨X',rfl⟩ := l.onto x
  obtain ⟨Y',rfl⟩ := l.onto y
  obtain ⟨Z',rfl⟩ := l.onto z
  obtain ⟨U',rfl⟩ := l.onto u
  obtain ⟨V',rfl⟩ := l.onto v
  obtain ⟨R',rfl⟩ := l.onto r
  obtain ⟨S',rfl⟩ := l.onto s
  obtain ⟨W',rfl⟩ := l.onto w
  have mul := wedge_image m.panel
    ((l.volume p (a:=east p) (b:=north p) rfl rfl).mpr vol)
    ((l.stretch_on p (a:=east p) (b:=north p) rfl rfl).mpr ((tangent_iff p a).mp g))
    ((l.stretch_on p (a:=east p) (b:=north p) rfl rfl).mpr ((tangent_iff p a).mp h))
    ((l.area p (a:=east p) (b:=north p) (z:=east p) rfl rfl).mpr ar)
    ((l.area p (a:=east p) (b:=north p) rfl rfl).mpr out)
  have t := (l.times p rfl rfl).mp mul
  exact p.incidence.rays.single (p.unit_right (product_axes t).1) t

theorem agrees_uniform (a : Anchor Q e) (c : Abelian Q e f) (eq : Agree K (Dual Q e true)) :
    UniformArea Q e f K := by
  constructor
  · intro x y
    obtain ⟨z,_,dz,_⟩ := dual_value p a c true x y
    exact ⟨z,(eq x y z).mpr dz⟩
  exact fun x y z _ _ k => unit_response p a c
    (((signed_equations p a c true).2 x y z).mpr ((eq x y z).mp k))

theorem tests_agree (a : Anchor Q e) (k : Tests Q e f K) : Agree K (Dual Q e true) := by
  have c : Abelian Q e f := consistent_comm p a (k.consistent p a)
  intro x y z
  obtain ⟨w,_,dw,one⟩ := dual_value p a c true x y
  have v : Volume Q e f x y w := ((signed_equations p a c true).2 x y w).mpr dw
  obtain ⟨r,t,s,t',out⟩ := v
  have support {l} (g : K x y l) : l=w := k.2.1 x y l g r s w
    ((tangent_iff p a).mpr t) ((tangent_iff p a).mpr t') out
  refine ⟨fun g => (support g).symm ▸ dw,?_⟩
  intro h
  obtain ⟨b,g⟩ := k.1 x y
  exact ((support g).trans (one z h).symm) ▸ g

theorem tests_iff (a : Anchor Q e) :
    Tests Q e f K ↔ Abelian Q e f ∧ Agree K (Dual Q e true) :=
  ⟨fun k => ⟨consistent_comm p a (k.consistent p a),tests_agree p a k⟩,
    fun h => (agrees_uniform p a h.1 h.2).tests p⟩

theorem tests_uniform (a : Anchor Q e) : Tests Q e f K ↔ UniformArea Q e f K :=
  ⟨fun k => let h := (tests_iff p a).mp k
            agrees_uniform p a h.1 h.2,fun u => u.tests p⟩

theorem consistent_iff (a : Anchor Q e) : Consistent Q e f ↔ Abelian Q e f :=
  ⟨consistent_comm p a,fun c =>
    ((agrees_uniform p a c (fun _ _ _ => Iff.rfl)).tests p).consistent p a⟩

#print axioms unit_response
#print axioms agrees_uniform
#print axioms tests_agree
#print axioms tests_iff
#print axioms tests_uniform
#print axioms consistent_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
