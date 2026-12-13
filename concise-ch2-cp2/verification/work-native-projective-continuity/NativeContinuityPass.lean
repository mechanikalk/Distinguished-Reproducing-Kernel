import NativeContinuityParameter

/-! Obtain the three operations at endpoints from a common observation at every marked index. No continuity or completeness premise. -/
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

open Flow (Parameter)
variable (turn : Basis.Turning Q e f i) (sep : Separated Q e f)
include turn sep

theorem pass_add (hx : Parameter Q e i U x) (hy : Parameter Q e i V y)
    (hz : Parameter Q e i W z)
    (all : ∀ j, Mark Q e j → ∃ u v w, U j u ∧ V j v ∧ W j w ∧ Plus Q e f u v w) :
    Plus Q e f x y z := by
  have ax := param_finite m turn hx (fun j mj => by obtain ⟨_,_,_,a,_⟩ := all j mj; exact ⟨_,a⟩)
  have ay := param_finite m turn hy (fun j mj => by obtain ⟨_,_,_,_,b,_⟩ := all j mj; exact ⟨_,b⟩)
  have az := param_finite m turn hz (fun j mj => by obtain ⟨_,_,_,_,_,c,_⟩ := all j mj; exact ⟨_,c⟩)
  obtain ⟨_,ho⟩ := m.tests.origin
  obtain ⟨_,sum⟩ := m.panel.moves.sum_exists ho (finite_axis ax) (finite_axis ay)
  have lim := add_end m (param_end m hx) (param_end m hy) sum
  have eq := endpoint_equal m sep sum.1 (finite_axis az) lim (param_end m hz) (by
    intro j mj
    obtain ⟨_,_,_,a,b,c,s⟩ := all j mj
    exact ⟨_,⟨_,_,a,b,s⟩,c⟩)
  exact eq ▸ sum

theorem pass_mul (hx : Parameter Q e i U x) (hy : Parameter Q e i V y)
    (hz : Parameter Q e i W z)
    (all : ∀ j, Mark Q e j → ∃ u v w, U j u ∧ V j v ∧ W j w ∧ Times Q e f u v w) :
    Times Q e f x y z := by
  have ax := param_finite m turn hx (fun j mj => by obtain ⟨_,_,_,a,_⟩ := all j mj; exact ⟨_,a⟩)
  have ay := param_finite m turn hy (fun j mj => by obtain ⟨_,_,_,_,b,_⟩ := all j mj; exact ⟨_,b⟩)
  have az := param_finite m turn hz (fun j mj => by obtain ⟨_,_,_,_,_,c,_⟩ := all j mj; exact ⟨_,c⟩)
  obtain ⟨_,sum⟩ := m.panel.moves.product_exists m.panel.reflection m.panel.projection (finite_axis ax) (finite_axis ay)
  have lim := mul_end m (param_end m hx) (param_end m hy) ax ay sum
  have eq := endpoint_equal m sep (product_axis sum) (finite_axis az) lim (param_end m hz) (by
    intro j mj
    obtain ⟨_,_,_,a,b,c,s⟩ := all j mj
    exact ⟨_,⟨_,_,a,b,s⟩,c⟩)
  exact eq ▸ sum

theorem pass_star (p : Relabel Q Q) (pe : p.send e=e) (hx : Parameter Q e i U x)
    (hy : Parameter Q e i V y)
    (all : ∀ j, Mark Q e j → ∃ u v, U j u ∧ V j v ∧ Conjugate Q e f (p.send u) v) :
    Conjugate Q e f (p.send x) y := by
  have ax := param_finite m turn hx (fun j mj => by obtain ⟨_,_,a,_⟩ := all j mj; exact ⟨_,a⟩)
  have ay := param_finite m turn hy (fun j mj => by obtain ⟨_,_,_,b,_⟩ := all j mj; exact ⟨_,b⟩)
  obtain ⟨_,cx⟩ := m.panel.moves.conjugate_exists m.panel.reflection
    ((map_radial p pe _).mp (finite_axis ax))
  have lim := star_end m p pe (param_end m hx) cx
  have eq := endpoint_equal m sep cx.2.1 (finite_axis ay) lim (param_end m hy) (by
    intro j mj
    obtain ⟨_,_,a,b,c⟩ := all j mj
    exact ⟨_,⟨_,a,c⟩,b⟩)
  exact eq ▸ cx

#print axioms pass_add
#print axioms pass_mul
#print axioms pass_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
