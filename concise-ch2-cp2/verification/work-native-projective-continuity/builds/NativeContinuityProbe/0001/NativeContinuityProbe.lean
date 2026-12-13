import NativeContinuityCommon

/-! One contact between two constant signals detects all infinitesimal offsets on the scalar line. -/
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

theorem still_source (gj : Generator Q e j) : Source Q e (Basis.Still Q e j) := by
  have p := m.panel
  obtain ⟨_,cj,_⟩ := ((generator_iff m).mp gj).imag_unit
  obtain ⟨o,ho⟩ := m.tests.origin
  refine ⟨⟨j,gj,X,j,fun x => x,fun _ => .imag,?_⟩,?_,Basis.still_live Q e j⟩
  · intro u v
    exact ⟨fun g => ⟨j,Basis.steady g.1 j,g.2⟩,fun ⟨_,recg,h⟩ => ⟨recg.mark,h⟩⟩
  · have z : Flow.SquareNorm Q e o o :=
      (skew_norm_iff p _ _).mpr ⟨o,p.mark_fixed (.zero ho),p.mul_zero (zero_axis ho) ho⟩
    rintro _ _ _ _ _ _ _ _ x y ⟨_,hx⟩ ⟨_,hy⟩ k plus
    subst x y
    exact ⟨o,o,o,e,(p.plus_iff _ _ _).mpr (p.moves.plus_zero cj.1 ho),z,
      (p.times_iff _ _ _).mpr (p.drawing_comm (p.mul_zero plus.2.2.1 ho)),
      pos_unit m,(p.plus_iff _ _ _).mpr (p.moves.commute ho (p.moves.plus_zero (.inl rfl) ho))⟩

theorem still_common (gj : Generator Q e j) : Common Q e (Basis.Still Q e j) j := by
  refine ⟨still_source m gj,?_⟩
  rintro u mu _ ⟨_,rfl⟩
  obtain ⟨_,rad,_⟩ := radius_exists m mu
  exact ⟨_,_,rad,.inl rfl,.inl rfl⟩

theorem still_offset (gj : Generator Q e j) (dsmall : Small Q e f d)
    (add : Plus Q e f j d x) : Common Q e (Basis.Still Q e j) x := by
  refine ⟨still_source m gj,?_⟩
  intro u mu v g
  obtain rfl := g.2
  obtain ⟨_,rad,pos⟩ := radius_exists m mu
  exact ⟨_,_,rad,.inl rfl,ball_reverse m pos (ball_from m add (dsmall _ pos))⟩

def Retains (Q : X → X → Prop) (e j k : X) :=
  ∀ x, Intersects Q e (Basis.Still Q e j) x → Q x k

theorem separated_of_contact (gj : Generator Q e j) (gk : Generator Q e k)
    (hit : Q j k) (test : Retains Q e j k) : Separated Q e f := by
  have p := m.panel
  obtain ⟨_,cj,_⟩ := ((generator_iff m).mp gj).imag_unit
  obtain ⟨_,ck,_⟩ := ((generator_iff m).mp gk).imag_unit
  obtain ⟨o,ho⟩ := m.tests.origin
  intro d hd
  obtain ⟨_,_,nd,_⟩ := hd _ (pos_unit m)
  obtain ⟨x,add⟩ := p.moves.sum_exists ho cj.1 (norm_input nd)
  have hx := test x (still_offset m gj hd add).2
  have eq := p.moves.radial_neighbor p.reflection p.incidence.rays ck.1 add.1 cj.1
    ((p.symmetric _ _).mp hx) ((p.symmetric _ _).mp hit)
  have zero := p.moves.cancel ho (eq ▸ add : Plus Q e f j d j) (p.moves.plus_zero cj.1 ho)
  exact zero.symm ▸ ho

theorem probe_pair (gj : Generator Q e j) : ∃ k, Generator Q e k ∧ Q j k := by
  have t := (generator_iff m).mp gj
  obtain ⟨_,opp,hit⟩ := t.turn
  exact ⟨_,(generator_iff m).mpr (opposite_turning t opp),hit⟩

theorem preserves_probe (g : PreservesTwo Q e Q)
    (gj : Generator Q e j) (gk : Generator Q e k) (hit : Q j k) : Retains Q e j k :=
  fun _ v => g ⟨still_source m gj,v⟩ (still_common m gk)
    (fun _ a => ⟨j,k,⟨a,rfl⟩,⟨a,rfl⟩,hit⟩)

#print axioms still_source
#print axioms still_common
#print axioms still_offset
#print axioms separated_of_contact
#print axioms probe_pair
#print axioms preserves_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
