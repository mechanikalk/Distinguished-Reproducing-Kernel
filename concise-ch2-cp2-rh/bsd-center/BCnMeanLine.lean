import BCnMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b d i j l m n p r s t u v x y z : X}

/-- At a live input the clearing quotient is unique. Only the
    prefixes actually present in the two scans need be compared. -/
theorem bcn_mean_equal (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ij : SameRow Q i j)
    (left : BOScan Q e o (BSpSlice Q e o G l) o i x)
    (right : BOScan Q e o (BSpSlice Q e o G l) o j y) : SameRow Q x y := by
  refine bo_prefix w am_refl ?_ left right ij
  rintro d b u v hd nd _ db ⟨q,h,_,dq,dh,qh⟩ ⟨r,g,_,br,bg,rg⟩
  have dr := am_move w br (am_rev db) am_refl am_refl
  exact am_congr w qh rg ((am_cancel w nd dq dr).mpr am_refl)
    (data.2.2 d b h g hd nd db dh bg)

/-- At every endpoint the sum A of reciprocal prefixes satisfies
    A + l P = (n + 1) R, where P and R are the ordinary and cleared
    reciprocal first scans. -/
theorem bcn_mean_first (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hl : rc_count Q e o l)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) n a) (nb : IntrinsicSum Q n e b) :
    ∃ p r x y, BOScan Q e o G o n p ∧ BOScan Q e o (BSpSlice Q e o G l) o n r ∧
      am_mul Q e o l p x ∧ am_mul Q e o b r y ∧ IntrinsicSum Q a x y := by
  have grp := an_group w
  have rl := cd_axis w hl
  refine mean (fun d v => ∀ b, IntrinsicSum Q d e b →
    ∃ p r x y, BOScan Q e o G o d p ∧ BOScan Q e o (BSpSlice Q e o G l) o d r ∧
      am_mul Q e o l p x ∧ am_mul Q e o b r y ∧ IntrinsicSum Q v x y) ?_ ?_ b nb
  · intro d v do' vo b db
    exact ⟨o,o,o,o,bo_start do' am_refl,bo_start do' am_refl,am_zero_right w rl,
      am_zero_right w (cd_axis w (rc_succ (rc_null do') db)),(rc_add_zero w am_refl).mpr vo⟩
  intro i d a v hi ih id' step b db
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨p,r,x,y,first,old,lp,dr,ax⟩ := ih d id'
  obtain ⟨hit,R,now,aR⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨j,t,hj,prev,jd,add⟩ := (bo_cases now).resolve_left (fun zero => nd zero.1)
  obtain ⟨_,s,⟨q,g,_,dq,dg,qg⟩,ts⟩ := add.resolve_right
    (fun no => no.1 (cd_zero w hd am_refl))
  have rt := bcn_mean_equal w data (rc_injective w id' jd am_refl) old prev
  have rs := (ag_rows w rt am_refl am_refl).mpr ts
  obtain ⟨P',pg⟩ := grp.reversible.toProbeSum.total p g
  obtain ⟨H,lg,_⟩ := am_total w rl g
  obtain ⟨L,lP,_⟩ := am_total w rl P'
  obtain ⟨U,dR,_⟩ := am_total w (cd_axis w hd) R
  obtain ⟨Y,bR,_⟩ := am_total w (cd_axis w (rc_succ hd db)) R
  have yH := ag_distrib w rs dr (bhc_assoc w dq qg lg) dR
  have aL := az_rotate w ax (ag_distrib w pg lp lg lP) yH
  exact ⟨P',R,L,Y,bo_next hi first id' (.inl ⟨hit,g,dg,pg⟩),now,lP,bR,
    bp_swap w aL (ad_right w grp db dR am_one_left bR) aR⟩

/-- Subtracting the newest first scan gives
    n A(n) = (n + 1) A(n−1) + l P(n). -/
theorem bcn_mean_change (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hl : rc_count Q e o l) (hn : rc_count Q e o n)
    (nm : SameRow Q n m) (nb : IntrinsicSum Q n e b)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) m a)
    (last : BOScan Q e o (BSpSlice Q e o G l) o m r) (ur : IntrinsicSum Q u r a)
    (first : BOScan Q e o G o n p) (lp : am_mul Q e o l p x)
    (bu : am_mul Q e o b u y) (na : am_mul Q e o n a z) : IntrinsicSum Q y x z := by
  have grp := an_group w
  obtain ⟨P',R,L,B,prev,cur,lP,bR,aL⟩ :=
    bcn_mean_first w data hl mean ((ag_rows w nm am_refl am_refl).mp nb)
  have pP := bo_prefix w am_refl (fun i j u v hi ni _ => data.2.2 i j u v hi ni)
    first prev nm
  have rR := bcn_mean_equal w data am_refl last cur
  have ax := (ag_rows w am_refl (am_congr w lp lP am_refl pP) am_refl).mpr aL
  obtain ⟨_,nr,_⟩ := am_total w (cd_axis w hn) r
  obtain ⟨E,nu,_⟩ := am_total w (cd_axis w hn) u
  obtain ⟨T,ux⟩ := grp.reversible.toProbeSum.total u x
  have Dr := ad_right w grp nb nr am_one_left (am_move w bR am_refl (am_rev rR) am_refl)
  have TD := grp.cancel (an_swap w (bp_swap w ur ax ux)) (an_swap w Dr) am_refl
  exact defect_assoc w (ad_right w grp nb nu am_one_left bu)
    ((ag_rows w am_refl am_refl TD).mp ux) (ag_distrib w ur nu nr na)

#print axioms bcn_mean_equal
#print axioms bcn_mean_first
#print axioms bcn_mean_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
