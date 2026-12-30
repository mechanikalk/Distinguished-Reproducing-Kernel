import BLfTailWindow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {G : X → X → Prop}

/-- Let n = p q + a, q = z + l and s + a + 1 = p. The contribution
    E of the last l cofactors satisfies
      p (T(z) + l P(z)) + E = A_p(n) + s P(z).
    For l² ≤ q it has the full bound k p |E| ≤ n², with a single
    cutoff on l independent of the spacing and remainder. -/
theorem blf_tail (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (shift : BWnShift Q e o G) :
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ b, rc_count Q e o b ∧ ∀ p n q a z l d v,
        rc_count Q e o p → ¬ SameRow Q p o → rc_count Q e o n →
        CountDivision Q e o p n q a → rc_count Q e o z → rc_count Q e o l →
        ¬ SameRow Q l o → Within Q e o b l → IntrinsicSum Q z l q →
        am_mul Q e o l l d → Within Q e o d q → BKAt Q e o G n p v →
        ∃ s t x y h u r j m E K W N, rc_count Q e o s ∧ IntrinsicSum Q a e t ∧
          IntrinsicSum Q s t p ∧ BOScan Q e o G o z x ∧ BOTotal Q e o G z y ∧
          am_mul Q e o l x h ∧ IntrinsicSum Q y h u ∧ am_mul Q e o p u r ∧
          am_mul Q e o s x j ∧ IntrinsicSum Q v j m ∧ IntrinsicSum Q r E m ∧
          am_mul Q e o k E K ∧ am_mul Q e o p K W ∧ am_mul Q e o n n N ∧
          Box Q e o W N := by
  intro k hk nk
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨c,two⟩ := plus e e
  obtain ⟨g,hg,ck⟩ := cd_mul w (rc_succ (count_one w) two) hk
  obtain ⟨b,hb,late⟩ := blf_tail_window w data shift g hg (aq_live w ck (ri_two_live w two) nk)
  refine ⟨b,hb,?_⟩
  intro p n q a z l d v hp np hn div hz hl nl bl zl ll dq obs
  have nq : ¬ SameRow Q q o := fun qo => nl (ro_proper w (roc_nonnegative w hz)
    (roc_nonnegative w hl) ((ag_rows w am_refl am_refl qo).mp zl)).2
  have sums := bo_sum_data w data
  obtain ⟨Y₁,total⟩ := bo_exists w sums (rc_null am_refl) div.1
  obtain ⟨T,pY,_⟩ := am_total w (cd_axis w hp) Y₁
  obtain ⟨s,t,X₁,J,hs,ae,st,right,sX,bal⟩ := bor_balance w data hp np hn div nq obs total pY
  obtain ⟨x,left⟩ := bo_exists w data (rc_null am_refl) hz
  obtain ⟨y,base⟩ := bo_exists w sums (rc_null am_refl) hz
  obtain ⟨h,lx,_⟩ := am_total w (cd_axis w hl) x
  obtain ⟨u,yh⟩ := plus y h
  obtain ⟨r,pu,_⟩ := am_total w (cd_axis w hp) u
  obtain ⟨j,sx,_⟩ := am_total w (cd_axis w hs) x
  obtain ⟨m,vj⟩ := plus v j
  obtain ⟨E,rE⟩ := grp.reversible.onto r m
  obtain ⟨K,kE,_⟩ := am_total w (cd_axis w hk) E
  obtain ⟨W,pK,_⟩ := am_total w (cd_axis w hp) K
  obtain ⟨N,_,nn⟩ := cd_mul w hn hn
  refine ⟨s,t,x,y,h,u,r,j,m,E,K,W,N,hs,ae,st,left,base,lx,yh,pu,sx,vj,rE,kE,pK,nn,?_⟩
  obtain ⟨U,xU⟩ := grp.reversible.onto x X₁
  obtain ⟨V,uV⟩ := grp.reversible.onto u Y₁
  obtain ⟨R,sU,_⟩ := am_total w (cd_axis w hs) U
  obtain ⟨S,pV,_⟩ := am_total w (cd_axis w hp) V
  obtain ⟨A,ER⟩ := plus E R
  have mR := defect_assoc w vj (ag_distrib w xU sx sU sX) bal
  have AS := grp.cancel (az_rotate w rE ER mR) (ag_distrib w uV pu pV pY) am_refl
  have gap := (ag_rows w am_refl am_refl AS).mp ER
  have hx := bo_signed w data left
  have hu := whole_add w (bo_signed w sums base) (whole_mul w (.inl hl) hx lx) yh
  have hm := whole_add w ((bk_at_data w data hn).2.1 p v hp np obs)
    (whole_mul w (.inl hs) hx sx) vj
  have hE := bpo_diff w hm (whole_mul w (.inl hp) hu pu) (an_swap w rE)
  obtain ⟨i,gU,_⟩ := am_total w (cd_axis w hg) U
  obtain ⟨j₁,gV,_⟩ := am_total w (cd_axis w hg) V
  obtain ⟨Q₁,_,qq⟩ := cd_mul w div.1 div.1
  have bounds := late z l q d Q₁ x y h u X₁ Y₁ U V i j₁ hz hl bl zl ll dq qq left base
    lx yh right total xU uV gU gV
  exact blf_tail_scale w two hk ck hp hn div hs ⟨t,rc_succ div.2.1 ae,st⟩
    hE qq pV sU gap gV gU bounds.2 bounds.1 kE pK nn

#print axioms blf_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
