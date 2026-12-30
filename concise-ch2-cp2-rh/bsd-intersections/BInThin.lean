import BPoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G H : X → X → Prop}
variable {e o f : X}

/-- At each endpoint the third total may be the sum or the difference.
    Test both inputs at twice the requested magnification. -/
theorem bin_thin_step (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (aux : BOData Q e o H)
    (rel : ∀ n a b c, BOTotal Q e o F n a → BOTotal Q e o G n b → BOTotal Q e o H n c →
      IntrinsicSum Q a b c ∨ IntrinsicSum Q a c b)
    (thin : BOThin Q e o F) (small : BOThin Q e o G) : BOThin Q e o H := by
  intro k hk nk
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,pk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have nj := aq_live w pk (ri_two_live w two) nk
  obtain ⟨b,hb,early⟩ := thin j hj nj
  obtain ⟨d,hd,late⟩ := small j hj nj
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hd
  refine ⟨l,hl,?_⟩
  intro n t u r hn nn ln right kt sq
  obtain ⟨bn,dn,_⟩ := after n ln
  obtain ⟨x,left⟩ := (bo_sum_data w (bo_sum_data w src)).1 n hn nn
  obtain ⟨y,mid⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  obtain ⟨s,jx,_⟩ := am_total w (cd_axis w hj) x
  obtain ⟨i,jy,_⟩ := am_total w (cd_axis w hj) y
  obtain ⟨v,jt,_⟩ := am_total w (cd_axis w hj) t
  refine bb_middle_half w two hk pk (bo_signed w (bo_sum_data w aux) right)
    (count_mul w hn hn sq) kt jt ?_
  intro m rr
  have first := early n x s r hn nn bn left jx sq
  have second := late n y i r hn nn dn mid jy sq
  rcases rel n x y t left mid right with xy|xt
  · exact be_plus w first second (ag_distrib w xy jx jy jt) rr
  exact bq_box_diff w second first (ag_distrib w (an_swap w xt) jt jx jy) rr

/-- Adding a thin reading preserves the test in both directions. -/
theorem bin_thin (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G) (aux : BOData Q e o H)
    (rel : ∀ n a b c, rc_count Q e o n → ¬ SameRow Q n o →
      F n a → G n b → H n c → IntrinsicSum Q a b c)
    (thin : BOThin Q e o F) : BOThin Q e o G ↔ BOThin Q e o H := by
  have add : ∀ n a b c, BOTotal Q e o F n a → BOTotal Q e o G n b → BOTotal Q e o H n c →
      IntrinsicSum Q a b c := by
    intro n a b c left mid right
    exact bk_sum (F:=BOScan Q e o F o) w (bo_sum_data w out) (bo_sum_data w aux)
      (fun _ _ _ _ _ _ => bk_sum (F:=F) w out aux rel) left mid right
  exact ⟨bin_thin_step w src out aux (fun n a b c l m r => .inl (add n a b c l m r)) thin,
    bin_thin_step w src aux out (fun n a c b l r m => .inr (add n a b c l m r)) thin⟩

#print axioms bin_thin_step
#print axioms bin_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
