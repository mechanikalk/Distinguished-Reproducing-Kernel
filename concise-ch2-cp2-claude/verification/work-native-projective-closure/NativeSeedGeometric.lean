import NativeSeedDirections
import NativeSeedCubeEquivalent

/-! Simultaneous incidence requirements, stated without scalar laws.
They transport along pointwise agreement, even when the new predicate
is a composite of tests on an observed kernel. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r t u v l m : X}


structure Geometric (Q : X → X → Prop) (e f i : X) : Prop where
  tests : Incidence Q e f
  motion : Movements Q e
  reflection : Reflection Q e f i
  exchange : Exchange Q e f
  no_box : ¬ Box Q

theorem geometric_iff : Geometric Q e f i ↔ ReciprocalPanel Q e f i :=
  ⟨fun g => ⟨⟨g.no_box,moves g.tests g.motion,g.reflection,g.tests.projection⟩,g.exchange⟩,
   fun h => ⟨h.incidence,h.movements,h.reflection,h.exchange,h.no_box⟩⟩

theorem geometric_limits : Geometric Q e f i ∧ Limits Q e f i ↔ Three Q e f i :=
  (and_congr geometric_iff Iff.rfl).trans joint_iff.symm

namespace Equivalent
variable {R : X → X → Prop} (s : Equivalent Q R)
include s

private def label (s : Equivalent Q R) : Relabel Q R :=
  ⟨id,fun h => h,fun x => ⟨x,rfl⟩,s⟩

private theorem reflection (r : Reflection Q e f i) : Reflection R e f i := by
  obtain ⟨m,u,v,k,t⟩ := r
  let g := label s
  let j : Relabel R R := ⟨m.send,m.inj,m.onto,
    fun x y => (s x y).symm.trans ((m.respects x y).trans (s _ _))⟩
  refine ⟨j,u,v,(g.opposite e f i (m.send i)).mp k,?_⟩
  intro x w hx hw
  exact (s w x).symm.trans ((t x w ((g.radial e x).mpr hx) ((g.radial e w).mpr hw)).trans
    (exists_congr fun c => and_congr (g.times e f w (m.send x) c) (g.opposite e f e c)))

private theorem projection (p : Projection Q e f) : Projection R e f := by
  let g := label s
  intro a b z t hz h ht
  obtain ⟨u,y,k,l,n⟩ := p a b z t ((g.grid e f a b z).mpr hz)
    (fun o => h ((and_congr (g.origin a) (g.radial f z)).mp o)) ((g.radial e t).mpr ht)
  refine ⟨u,y,(g.grid e f t y u).mp k,(g.radial u z).mp l,?_⟩
  intro x v w i j m
  exact n x v w ((g.grid e f a b x).mpr i) ((g.grid e f t v w).mpr j) ((g.radial w x).mpr m)

private theorem no_box (h : ¬ Box Q) : ¬ Box R := by
  rintro ⟨x,y,z,w,a,b,c,d,u,v⟩
  exact h ⟨x,y,z,w,a,b,(s x z).mpr c,(s y z).mpr d,(s x w).mpr u,(s y w).mpr v⟩

theorem incidence (p : Incidence Q e f) : Incidence R e f := by
  let g := label s
  obtain ⟨o,ho⟩ := p.origin
  refine ⟨⟨o,(s.origin o).mp ho⟩,fun he => p.unit ((s.origin e).mpr he),
    fun x rx hit => p.normal x ((s.radial _ _).mpr rx) ((s _ _).mpr hit),
    projection s p.projection,?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨a,b,h⟩ := p.cover x
    exact ⟨a,b,(g.grid e f a b x).mp h⟩
  · intro a z x hz h
    exact p.strip a z x ((g.origin z).mpr hz) ((g.grid e f a z x).mpr h)
  · intro a b x y gx gy
    obtain ⟨row,col⟩ := p.labels ((g.grid e f a b x).mpr gx) ((g.grid e f a b y).mpr gy)
    exact ⟨(s.row x y).mp row,fun z => (s z x).symm.trans ((col z).trans (s z y))⟩
  · intro x a axis
    exact (s x a).symm.trans ((p.reverse x a
      ((or_congr (s.radial e a) (s.radial f a)).mpr axis)).trans (s a x))
  · intro z a b x y hz gx gy
    exact (s x y).symm.trans ((p.calibration ((s.origin _).mpr hz) ((g.grid e f z a x).mpr gx)
      ((g.grid e f z b y).mpr gy)).trans (s a b))
  · exact fun left right ray => p.concurrent ((s _ _).mpr left) ((s _ _).mpr right)
      ((s.radial _ _).mpr ray)

theorem movements (p : Movements Q e) : Movements R e := by
  obtain ⟨T,h⟩ := p.shifts
  refine ⟨⟨T,⟨h.total,fun zero => h.zero ((s.origin _).mpr zero),?_⟩,h.onto,?_⟩,?_⟩
  · exact fun nk a b l r => (s.same _ _ _).mp (h.compatible
      (fun h => nk ((s.origin _).mp h)) ((s.same _ _ _).mpr a) ((s.same _ _ _).mpr b) l r)
  · exact fun nk a b test => (s.same _ _ _).mp (h.back
      (fun h => nk ((s.origin _).mp h)) a b ((s.same _ _ _).mpr test))
  · intro x rx
    obtain ⟨D,hD,k⟩ := p.dilations x ((s.radial e x).mpr rx)
    exact ⟨D,(s.dilation D).mp hD,k⟩

theorem geometric (q : Geometric Q e f i) : Geometric R e f i :=
  ⟨s.incidence q.tests,s.movements q.motion,reflection s q.reflection,
    fun {x y a} panel edge => (s y x).mp
      (q.exchange (((label s).grid e f a e y).mpr panel) ((s x y).mpr edge)),no_box s q.no_box⟩

theorem panel (q : ReciprocalPanel Q e f i) : ReciprocalPanel R e f i :=
  geometric_iff.mp (s.geometric (geometric_iff.mpr q))

#print axioms geometric
#print axioms panel
end Equivalent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
