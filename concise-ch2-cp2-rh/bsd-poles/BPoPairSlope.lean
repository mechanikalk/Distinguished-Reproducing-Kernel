import BPoChoose
import BPoMultiple

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n A B x y u v : X}

/-- A clearing for the abscissa also clears the ordinate after
    passing through the point equation and the square test. -/
theorem bpo_pair_ordinate (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (cx : BPoClear Q e o n x) :
    BPoClear Q e o n y := by
  obtain ⟨_,ry,r,s,t,h,k,⟨_,xx,cube⟩,Ax,rs,tB,yy,ko⟩ := pt
  have cr := bpo_mul w prime cx (bpo_mul w prime cx cx xx) cube
  have cs := bpo_mul w prime (bpo_whole w prime hA) cx Ax
  have ch := bpo_add w prime (bpo_add w prime cr cs rs) (bpo_whole w prime hB) tB
  exact bpo_square w prime ry yy (bpo_clear_move w ch (am_rev ((rc_add_zero w am_refl).mp ko)))

/-- A secant either returns a pole or has a slope that can be
    cleared away from n, since its square is the sum of the three positions. -/
theorem bpo_pair_slope (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B u v)
    (ne : ¬ SameRow Q x u)
    (cx : BPoClear Q e o n x) (cu : BPoClear Q e o n u) :
    (∃ z, BULine Q e o A B x u z ∧ BPoAt Q e o n n z) ∨
    ∃ m d, BPLineAt Q e o o m d x y ∧ BPLineAt Q e o o m d u v ∧ BPoClear Q e o n m := by
  obtain ⟨z,t,m,d,chord⟩ := bcu_secant w hA hB pt other ne
  have line := (bcu_lines w chord).1
  obtain ⟨_,_,last,rm,_,lx,lu,_,l,r,xu,lz,mm⟩ := chord
  rcases bpo_either w prime last.1 with pole|cz
  · exact .inl ⟨z,line,pole⟩
  have cr := bpo_add w prime (bpo_add w prime cx cu xu) cz lz
  exact .inr ⟨m,d,lx,lu,bpo_square w prime rm mm cr⟩

#print axioms bpo_pair_ordinate
#print axioms bpo_pair_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
