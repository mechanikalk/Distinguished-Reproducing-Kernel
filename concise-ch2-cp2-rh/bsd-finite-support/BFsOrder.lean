import BFsCut
import BFsInside
import BFsSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The unit belongs to every support. With no primes it is the
    only retained entry. No positive number of further passes can
    fade on this row, since that would force a negative entry. -/
theorem bfs_zero (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (te : SameRow Q t e) (j : X) :
    BOFades Q e o (BFsKeep Q o (BFsInside Q e o t) F) j ↔ SameRow Q j o := by
  refine ⟨?_,fun jo => ⟨_,bo_begin jo,bfs_unit w data one te⟩⟩
  intro fade
  refine (hs_row_cases w j o).resolve_right ?_
  intro nj
  have he := count_one w
  have ne := am_one_live w
  have kept := bfs_keep w data (bfs_inside w (count_move w he (am_rev te)))
  have unit : BFsKeep Q o (BFsInside Q e o t) F e e :=
    .inl ⟨fun _ _ hit => cd_move w hit am_refl (am_rev te),one⟩
  have out := bsp_rough_data w kept he ne
  have test := (be_finite_fades w out kept (bsp_rough_unit w kept) j).mpr fade
  have low := bsp_low w out (bsp_rough_one w he ne unit) nj test he ne
  obtain ⟨n,x,hn,nn,_,nx,neg⟩ := bsp_entry w kept unit he ne low
  have hx : rc_count Q e o x := by
    rcases nx with ⟨support,fx⟩|⟨_,xo⟩
    · have en : SameRow Q e n := by
        refine am_rev ((hs_row_cases w n e).resolve_right ?_)
        intro other
        obtain ⟨p,hp,pn⟩ := count_prime_factor w hn nn other
        exact bsp_avoid_unit w n p hp pn (cd_move w (support p hp pn) am_refl te)
      exact count_move w he (data.2.2 e n e x he ne en one fx)
    exact rc_null xo
  exact read_no_back w neg ⟨x,hx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩

/-- Restrict any original layer to all intersections of a fixed
    finite set of prime directions, allowing arbitrary exponents.
    Its exact order under the original growth test is zero. -/
theorem bfs_order (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (j : X) :
    BOFades Q e o (BFsKeep Q o (BFsInside Q e o t) G) j ↔ SameRow Q j o := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  refine count_prime_induction w ht nt
    (fun t => BOFades Q e o (BFsKeep Q o (BFsInside Q e o t) G) j ↔ SameRow Q j o)
    (fun _ te => bfs_zero w data one te j) ?_
  intro p s u hp hs _ prev ps
  have hu := count_mul w hp.1 hs ps
  have ok := bfs_inside w hu
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_inside w hs)
  rcases cd_decide w hp.1 hs with hit|miss
  · exact (be_finite_fades w left right (bfs_dup w data hp hs ps hit) j).trans prev
  have stable := bfs_stable w hp hu ⟨s,hs,ps⟩
  have cut := bfs_keep w (bsp_cut_data w data hp) ok
  exact (bfs_cut w hA hB mask path hp ok stable j).trans
    ((be_finite_fades w cut right (bfs_step w data hp hs ps miss) j).trans prev)

#print axioms bfs_zero
#print axioms bfs_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
