import BYcMeanHead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C E H J N S T U V W Y Z : X} {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}
variable {R₀ : Prop}

/-- Build both mass scans with the same consecutive triple and the
    same quotient at each index. The counter i advances only while
    the charge E is needed, so it never passes the fixed cutoff. -/
theorem byc_mean_scan (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hz : Aligned Q e z) (hβ : rc_count Q e o β) (hE : rc_count Q e o E)
    (early : ∀ i x a u r, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i β →
      BOTotal Q e o G i x → BOTotal Q e o (BSmSize Q e o G) i a →
      am_mul Q e o z x u → IntrinsicSum Q u E r → Within Q e o a r)
    (dom : ∀ n x a y, rc_count Q e o n → Within Q e o β n →
      BOTotal Q e o G n x → BOTotal Q e o (BSmSize Q e o G) n a →
      am_mul Q e o z x y → Smaller Q e o a y ∨ R₀)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (cover : BCnCovers Q e o n l)
    (El : am_mul Q e o E l H) :
    (∃ s t x i y r, BOScan Q e o (BCnPart Q e o G l) o n s ∧
      BOScan Q e o (BCnPart Q e o (BSmSize Q e o G) l) o n t ∧ am_mul Q e o z s x ∧
      rc_count Q e o i ∧ Within Q e o i n ∧ Within Q e o i β ∧ am_mul Q e o i H y ∧
      IntrinsicSum Q x y r ∧ Within Q e o t r) ∨ R₀ := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hH := count_mul w hE hl El
  refine rc_induct hn (fun j => Within Q e o j n →
    (∃ s t x i y r, BOScan Q e o (BCnPart Q e o G l) o j s ∧
      BOScan Q e o (BCnPart Q e o (BSmSize Q e o G) l) o j t ∧ am_mul Q e o z s x ∧
      rc_count Q e o i ∧ Within Q e o i j ∧ Within Q e o i β ∧ am_mul Q e o i H y ∧
      IntrinsicSum Q x y r ∧ Within Q e o t r) ∨ R₀) ?_ ?_ (bo_inside w)
  · intro j jo _
    exact .inl ⟨o,o,o,o,o,o,bo_start jo am_refl,bo_start jo am_refl,am_zero_right w hz,
      rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev jo)⟩,
      ⟨β,hβ,(zero β).1⟩,am_zero_left,(zero o).2,bo_inside w⟩
  intro j d hj ih jd dn
  have step : Within Q e o j d := ⟨e,count_one w,jd⟩
  rcases ih (within_trans w step dn) with ⟨s,t,x,i,y,r,left,right,zs,hi,ij,ib,iH,xy,tr⟩|done
  · have hd := rc_succ hj jd
    have nd := roc_live w hj jd
    obtain ⟨b,db⟩ := plus d e
    obtain ⟨c,bc⟩ := plus b e
    have hb := rc_succ hd db
    obtain ⟨u,hu,dc⟩ := cd_mul w hd (rc_succ hb bc)
    obtain ⟨v,hv,bu⟩ := cd_mul w hb hu
    obtain ⟨q,hq,vq⟩ := cover d b c u v hd nd dn db bc dc bu
    obtain ⟨p,read⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hd
    obtain ⟨a,mag⟩ := bo_exists w (bo_sum_data w (bmag_size_data w data)) (rc_null am_refl) hd
    obtain ⟨g,qp,_⟩ := am_total w (cd_axis w hq) p
    obtain ⟨h,qa,_⟩ := am_total w (cd_axis w hq) a
    obtain ⟨S,sg⟩ := plus s g
    obtain ⟨T,th⟩ := plus t h
    have L : BOScan Q e o (BCnPart Q e o G l) o d S := bo_next hj left jd
      (.inl ⟨cd_zero w hd am_refl,g,⟨b,c,u,v,q,p,db,bc,dc,bu,hq,vq,read,qp⟩,sg⟩)
    have R : BOScan Q e o (BCnPart Q e o (BSmSize Q e o G) l) o d T := bo_next hj right jd
      (.inl ⟨cd_zero w hd am_refl,h,⟨b,c,u,v,q,a,db,bc,dc,bu,hq,vq,mag,qa⟩,th⟩)
    obtain ⟨U,zp,_⟩ := am_total w hz p
    obtain ⟨V,zg,_⟩ := am_total w hz g
    obtain ⟨Y,zS,_⟩ := am_total w hz S
    have qU := packet_commute w zp qp zg
    have xV := ag_distrib w sg zs zg zS
    rcases bds_bound w (.inl hd) hβ with ⟨j',hj',_,bj⟩|small
    · rcases dom d p a U hd ⟨j',hj',bj⟩ read mag zp with ⟨ρ,hρ,_,gap⟩|done
      · obtain ⟨Z,rV⟩ := plus r V
        exact .inl ⟨S,T,Y,i,y,Z,L,R,zS,hi,within_trans w ij step,ib,iH,bp_swap w xy rV xV,
          bds_harmonic_add w tr (be_mono w hq ⟨ρ,hρ,gap⟩ qa qU) th rV⟩
      exact .inr done
    have nv := aq_live w bu (roc_live w hd db) (aq_live w dc nd (roc_live w hb bc))
    have ql := be_mono w hq (be_pos w hv nv) (am_one_right w (cd_axis w hq))
      (aq_comm w vq (cd_axis w hq))
    obtain ⟨D,UE⟩ := plus U E
    obtain ⟨A,qD,_⟩ := am_total w (cd_axis w hq) D
    obtain ⟨B,_,qE⟩ := cd_mul w hq hE
    obtain ⟨J,VH⟩ := plus V H
    have hA := be_mono w hq (early d p a U D hd nd small read mag zp UE) qa qD
    have BH := be_mono w hE ql (aq_comm w qE (cd_axis w hE)) El
    have hJ := within_trans w hA (bds_harmonic_add w (bo_inside w) BH
      (ag_distrib w UE qU qE qD) VH)
    obtain ⟨k,ik⟩ := plus i e
    obtain ⟨N,_,kH⟩ := cd_mul w (rc_succ hi ik) hH
    obtain ⟨Z,rJ⟩ := plus r J
    have kd := bds_harmonic_add w ij (bo_inside w) ik jd
    exact .inl ⟨S,T,Y,k,N,Z,L,R,zS,rc_succ hi ik,kd,within_trans w kd small,kH,
      bp_grid w xy VH rJ xV (ad_right w grp ik iH am_one_left kH),
      bds_harmonic_add w tr hJ th rJ⟩
  exact .inr done

#print axioms byc_mean_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
