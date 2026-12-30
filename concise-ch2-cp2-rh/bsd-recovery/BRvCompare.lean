import BRvMean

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

/-- If the double totals are ordered and differ at d, then the
    difference of the two cleared mass scans, multiplied by d(d+1)(d+2),
    is at least the clearing count at every endpoint from d onwards. -/
theorem brv_compare (w : rw_marked Q e o f M D P)
    (lo : BOData Q e o F) (hi : BOData Q e o G)
    (le : ∀ n a b, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o n N → BOTotal Q e o F n a → BOTotal Q e o G n b → Within Q e o a b)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (da : BOTotal Q e o F d a) (db : BOTotal Q e o G d b) (ne : ¬ SameRow Q a b)
    (dj : IntrinsicSum Q d e j) (jk : IntrinsicSum Q j e k)
    (dk : am_mul Q e o d k p) (jp : am_mul Q e o j p m)
    (hn : rc_count Q e o N) (cover : BCnCovers Q e o N l) :
    ∃ s t g, BOScan Q e o (BCnPart Q e o F l) o N s ∧
      BOScan Q e o (BCnPart Q e o G l) o N t ∧ rc_count Q e o g ∧ IntrinsicSum Q s g t ∧
      ∀ y, am_mul Q e o m g y → Within Q e o d N → Within Q e o l y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hm := count_mul w (rc_succ hd dj) (count_mul w hd (rc_succ (rc_succ hd dj) jk) dk) jp
  have left := bo_sum_data w (bo_sum_data w lo)
  have right := bo_sum_data w (bo_sum_data w hi)
  refine rc_induct hn (fun i => Within Q e o i N →
    ∃ s t g, BOScan Q e o (BCnPart Q e o F l) o i s ∧
      BOScan Q e o (BCnPart Q e o G l) o i t ∧ rc_count Q e o g ∧ IntrinsicSum Q s g t ∧
      ∀ y, am_mul Q e o m g y → Within Q e o d i → Within Q e o l y) ?_ ?_ (bo_inside w)
  · intro i io _
    refine ⟨o,o,o,bo_start io am_refl,bo_start io am_refl,rc_null am_refl,
      (rc_add_zero w am_refl).mpr am_refl,?_⟩
    rintro _ _ ⟨z,hz,dz⟩
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hz)
      ((ag_rows w am_refl am_refl io).mp dz)).1).elim
  intro r i hr ih ri lim
  obtain ⟨s,t,g,first,second,hg,sg,old⟩ := ih (within_trans w ⟨e,count_one w,ri⟩ lim)
  have hI := rc_succ hr ri
  have ni := roc_live w hr ri
  obtain ⟨u,iu⟩ := plus i e
  obtain ⟨v,uv⟩ := plus u e
  have hu := rc_succ hI iu
  obtain ⟨x,hx,iv⟩ := cd_mul w hI (rc_succ hu uv)
  obtain ⟨z,_,ux⟩ := cd_mul w hu hx
  obtain ⟨q,hq,zq⟩ := cover i u v x z hI ni lim iu uv iv ux
  obtain ⟨A,iA⟩ := left.1 i hI ni
  obtain ⟨B,iB⟩ := right.1 i hI ni
  obtain ⟨c,hc,Ac⟩ := le i A B hI ni lim iA iB
  obtain ⟨U,qA,_⟩ := am_total w (cd_axis w hq) A
  obtain ⟨V,qB,_⟩ := am_total w (cd_axis w hq) B
  obtain ⟨W,hW,qc⟩ := cd_mul w hq hc
  obtain ⟨S,sU⟩ := plus s U
  obtain ⟨T,tV⟩ := plus t V
  obtain ⟨Y,gW⟩ := plus g W
  refine ⟨S,T,Y,bo_next hr first ri (.inl ⟨cd_zero w hI am_refl,U,
    ⟨u,v,x,z,q,A,iu,uv,iv,ux,hq,zq,iA,qA⟩,sU⟩),bo_next hr second ri
    (.inl ⟨cd_zero w hI am_refl,V,⟨u,v,x,z,q,B,iu,uv,iv,ux,hq,zq,iB,qB⟩,tV⟩),
    count_add w hg hW gW,bp_grid w sg (ag_distrib w Ac qA qc qB) tV sU gW,?_⟩
  intro y my di
  rcases hs_row_cases w d i with eq|miss
  · have nc : ¬ SameRow Q c o := fun co => ne (am_trans (left.2.2 d i a A hd nd eq da iA)
      (am_trans ((rc_add_zero w co).mp Ac) (am_rev (right.2.2 d i b B hd nd eq db iB))))
    have ju := (an_group w).single ((ag_rows w eq am_refl am_refl).mp dj) iu
    have kv := (an_group w).single ((ag_rows w ju am_refl am_refl).mp jk) uv
    have mz := am_congr w jp ux ju (am_congr w dk iv eq kv)
    have qW := be_mono w hq (be_pos w hc nc) (am_one_right w (cd_axis w hq)) qc
    exact be_mono w hm (within_trans w qW ⟨g,hg,an_swap w gW⟩)
      (am_move w zq (am_rev mz) am_refl am_refl) my
  obtain ⟨E,_,mg⟩ := cd_mul w hm hg
  exact within_trans w (old E mg (bqh_back w ri di miss))
    (be_mono w hm ⟨W,hW,gW⟩ mg my)

#print axioms brv_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
