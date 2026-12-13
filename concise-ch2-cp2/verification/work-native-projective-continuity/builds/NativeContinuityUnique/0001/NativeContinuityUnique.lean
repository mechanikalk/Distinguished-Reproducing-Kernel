import NativeContinuityTail
import NativeContinuityStill

/-! Separation at zero forces equal endpoints even for distinct graphs sharing just one sample per mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (m : Mobile Q e f i)
include m

theorem close_chain (rx : Radial Q e x) (ht : Positive Q e t) :
    ∃ a, Positive Q e a ∧ ∀ {y z}, Ball Q e z x a → Ball Q e z y a → Ball Q e y x t := by
  obtain ⟨_,pa,g⟩ := bound_quarter m ht
  refine ⟨_,pa,?_⟩
  intro y z zx zy
  obtain ⟨_,xu,u⟩ := (ball_iff m rx pa).mp zx
  obtain ⟨_,zv,v⟩ := (ball_iff m xu.1 pa).mp (ball_reverse m pa zy)
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,sum⟩ := m.panel.moves.sum_exists ho ((m.panel.plus_iff _ _ _).mpr xu).2.1
    ((m.panel.plus_iff _ _ _).mpr zv).2.1
  exact ball_from m (m.panel.moves.regroup m.panel.reflection m.panel.projection m.panel.no_box
    xu sum zv) (g u v sum)

theorem endpoint_equal (sep : Separated Q e f) (rx : Radial Q e x) (ry : Radial Q e y)
    (a : End Q e U x) (b : End Q e V y)
    (common : ∀ j, Mark Q e j → ∃ z, U j z ∧ V j z) : x=y := by
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨d,add⟩ := m.panel.moves.solve ho rx ry
  have zero : Origin Q d := by
    apply sep
    intro t ht
    obtain ⟨_,pr,k⟩ := close_chain m rx ht
    obtain ⟨j,mj,u,v⟩ := take_sample m (both_tails m (at_end a pr) (at_end b pr))
    obtain ⟨_,val,out⟩ := common j mj
    exact ball_to m ht add (k (u _ val) (v _ out))
  exact m.panel.moves.single ho (m.panel.moves.plus_zero rx zero) add

theorem unique_end (sep : Separated Q e f) : OneEnd Q e i := by
  intro U x y h k
  apply endpoint_equal m sep (control_star_axis m (.inl h)) (control_star_axis m (.inl k))
    h.1.2.2 k.1.2.2
  intro j mj
  obtain ⟨_,v⟩ := map_live_term h.2 mj
  exact ⟨_,v,v⟩

theorem close_add (ht : Positive Q e t) :
    ∃ a, Positive Q e a ∧ ∀ {x y z u v w}, Plus Q e f x y z → Plus Q e f u v w →
      Ball Q e u x a → Ball Q e v y a → Ball Q e w z t := by
  obtain ⟨_,pa,g⟩ := bound_quarter m ht
  refine ⟨_,pa,?_⟩
  intro x y z u v w xy uv ux vy
  have p := m.panel
  have h := (p.plus_iff _ _ _).mpr xy
  obtain ⟨_,xa,fst⟩ := (ball_iff m h.1 pa).mp ux
  obtain ⟨_,yb,snd⟩ := (ball_iff m h.2.1 pa).mp vy
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,sum⟩ := p.moves.sum_exists ho ((p.plus_iff _ _ _).mpr xa).2.1
    ((p.plus_iff _ _ _).mpr yb).2.1
  exact ball_from m (Interpolation.crossed p xa yb xy sum uv) (g fst snd sum)

#print axioms close_chain
#print axioms endpoint_equal
#print axioms unique_end
#print axioms close_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
