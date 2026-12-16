import ReturnForcedComponents

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {P R U V A B C T W : X → X → Prop}


/-- Exchange the two coordinates. Both are specified by the action
    on matched rays, with all representatives of a row admitted. -/
def fj_swap (Q : X → X → Prop) (o a i x y : X) :=
  ∃ b c d w r s, fj_match Q o a i b c ∧ fj_match Q o i a d w ∧
    IntrinsicSum Q b d r ∧ IntrinsicSum Q c w s ∧ SameRow Q x r ∧ SameRow Q y s

theorem fj_swap_back (g : fj_base Q e o M) (h : fj_swap Q o a i x y) :
    fj_swap Q o a i y x := by
  obtain ⟨b,c,d,w,r,s,j,l,p,q,xr,ys⟩ := h
  have t := fj_addition g
  obtain ⟨s',q'⟩ := t.reversible.total w c
  obtain ⟨r',p'⟩ := t.reversible.total d b
  have reverse {a i b c : X} : fj_match Q o a i b c → fj_match Q o i a c b :=
    fun z => z.imp And.symm (fun ⟨_,_,m,u,v⟩ => ⟨_,_,m,v,u⟩)
  exact ⟨w,d,c,b,s',r',reverse l,reverse j,q',p',
    fun k => (ys k).trans (t.comm q q' k),fun k => (xr k).trans (t.comm p p' k)⟩

theorem fj_swap_total (g : fj_base Q e o M) (ra : Radial Q e a)
    (na : ¬ Origin Q a) (ni : ¬ Origin Q i) (ei : sx_quiet Q e i) (ai : sx_quiet Q a i)
    (x : X) : ∃ y, fj_swap Q o a i x y := by
  obtain ⟨b,d,r,ab,id',p,xr⟩ := fj_components g ra na ni ei ai x
  obtain ⟨c,j⟩ := fj_partner g na ab i
  obtain ⟨w,l⟩ := fj_partner g ni id' a
  obtain ⟨s,q⟩ := (fj_addition g).reversible.total c w
  exact ⟨s,b,c,d,w,r,s,j,l,p,q,xr,fun _ => Iff.rfl⟩

theorem fj_swap_test (g : fj_base Q e o M) (xy : fj_swap Q o a i x y)
    (h : fj_sense Q a u i v) (k : fj_sense Q i u a v) :
    fj_sense Q x u y v := by
  obtain ⟨b,c,d,w,r,s,j,l,p,q,xr,ys⟩ := xy
  intro _ _ n m test un vm
  exact (xr n).trans ((fj_merge g (fj_scale_first g h j) (fj_scale_first g k l) p q
    test un vm).trans (ys m).symm)

/-- Agreement of the four frame entries extends to every point
    and every scalar probe, even when names repeat off the axis. -/
theorem fj_swap_all (g : fj_base Q e o M)
    (h : fj_sense Q a a i i) (k : fj_sense Q i a a i)
    (xu : fj_swap Q o a i x u) (yv : fj_swap Q o a i y v) :
    fj_sense Q x y u v := by
  intro _ _ _ _ p t s
  exact fj_swap_test g xu
    (fj_transpose g.1 (fj_swap_test g yv h k))
    (fj_transpose g.1 (fj_swap_test g yv (fj_reverse_sense k) (fj_reverse_sense h))) p t s

theorem fj_swap_turn (g : fj_base Q e o M) (ra : Radial Q e a)
    (na : ¬ Origin Q a) (ni : ¬ Origin Q i) (ei : sx_quiet Q e i) (ai : sx_quiet Q a i)
    (h : fj_sense Q a a i i) : sc_turn Q (fj_swap Q o a i) := by
  have k : fj_sense Q i a a i := by
    intro U V u v p au iv
    have z := (fj_origin g).1
    have s : Same Q a i o := fun t rt =>
      ⟨fun hi => (ai t rt hi).elim,fun hi => (z t hi).elim⟩
    have l : Same Q i a o := fun t rt =>
      ⟨fun hi => (fj_reverse g ni ai t rt hi).elim,fun hi => (z t hi).elim⟩
    exact ⟨fun hi => (z _ ((fj_probe g.1 s (p.1.aligned au)).mp hi)).elim,
      fun hi => (z _ ((fj_probe g.1 l (p.1.aligned iv)).mp hi)).elim⟩
  have total := fj_swap_total g ra na ni ei ai
  refine ⟨total,fun y => (total y).imp (fun _ => fj_swap_back g),?_⟩
  intro x y u v xu yv U V p
  obtain ⟨b,yb⟩ := p.1.1 y
  obtain ⟨c,vc⟩ := p.1.1 v
  exact (rb_hit g.1 p yb x).trans ((fj_swap_all g h k xu yv p yb vc).trans
    (rb_hit g.1 p vc u).symm)

theorem fj_swap_axis (g : fj_base Q e o M) (a i : X) : fj_swap Q o a i i a := by
  have z := (fj_addition g).reversible.zero (fj_origin g).1
  exact ⟨o,o,i,a,i,a,.inl ⟨rfl,rfl⟩,.inr ⟨_,_,sc_refl Q,rfl,rfl⟩,
    (z i).1,(z a).1,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

#print axioms fj_swap
#print axioms fj_swap_back
#print axioms fj_swap_total
#print axioms fj_swap_test
#print axioms fj_swap_all
#print axioms fj_swap_turn
#print axioms fj_swap_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
