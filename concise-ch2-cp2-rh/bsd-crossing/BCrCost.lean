import BCrFirst
import BCrGap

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

/-- With l=2r and k=3r, three copies of l times the square pay for
    two copies of k times that same square. -/
theorem bcr_three (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : IntrinsicSum Q r r l)
    (lr : IntrinsicSum Q l r k) (ls : am_mul Q e o l s x) (ks : am_mul Q e o k s u)
    (uu : IntrinsicSum Q u u v) (two : IntrinsicSum Q e e p) (next : IntrinsicSum Q p e a) :
    am_mul Q e o a x v := by
  obtain ⟨R',rs,_⟩ := am_total w (cd_axis w hr) s
  obtain ⟨y,xx⟩ := (an_group w).reversible.toProbeSum.total x x
  have xR := ad_right w (an_group w) lr ls rs ks
  have yx := bp_grid w xR xR uu xx (ad_right w (an_group w) rr rs rs ls)
  obtain ⟨z,ax,_⟩ := am_total w (cd_axis w (rc_succ (rc_succ (count_one w) two) next)) x
  exact am_move w ax am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) next ((ri_double w two).mpr xx) am_one_left ax) yx)

/-- Keep one possible early cost c at each spacing. If each first
    sum below n costs at most k·q²+c, the sum at spacings other than
    one costs at most l·n²+c·n. No sign of an entry is prescribed. -/
theorem bcr_cost (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hm : rc_count Q e o m)
    (hr : rc_count Q e o r) (rr : IntrinsicSum Q r r l) (lr : IntrinsicSum Q l r k)
    (hc : rc_count Q e o c) (sq : am_mul Q e o n n s) (ls : am_mul Q e o l s x)
    (cn : am_mul Q e o c n z) (xz : IntrinsicSum Q x z y)
    (raw : BOScan Q e o G o n u) (pass : BOScan Q e o (BODiv Q e o G) o n v)
    (prev : ∀ q b d t j h, rc_count Q e o q → Smaller Q e o q n → BOScan Q e o G o q b →
      am_mul Q e o q q d → am_mul Q e o k d t → IntrinsicSum Q t c j →
      am_mul Q e o m b h → Box Q e o h j) :
    ∃ b t, IntrinsicSum Q u b v ∧ am_mul Q e o m b t ∧ Box Q e o t y := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hl := count_add w hr hr rr
  have hk := count_add w hl hr lr
  have hs := count_mul w hn hn sq
  have hx := count_mul w hl hs ls
  obtain ⟨U',_,ks⟩ := cd_mul w hk hs
  obtain ⟨V',uu⟩ := plus U' U'
  obtain ⟨sum,unit⟩ := bcr_first w data hn nn raw pass
  let Paid (i j : X) := ¬ SameRow Q i o ∧ ∃ d a g b t Y Z B W, IntrinsicSum Q i i d ∧ IntrinsicSum Q d e a ∧
    rc_count Q e o g ∧ am_mul Q e o a g W ∧ Within Q e o V' W ∧
    IntrinsicSum Q u b j ∧ am_mul Q e o m b t ∧ Box Q e o t B ∧
    am_mul Q e o c i Z ∧ IntrinsicSum Q x Z Y ∧ IntrinsicSum Q B g Y
  have result : (SameRow Q n o ∧ SameRow Q v o) ∨ Paid n v := by
    refine sum (fun i j => (SameRow Q i o ∧ SameRow Q j o) ∨ Paid i j)
      (fun _ _ io jo => .inl ⟨io,jo⟩) ?_
    intro i a j h hi ih step more
    have ha := rc_succ hi step
    have na := roc_live w hi step
    obtain ⟨_,b,term,jb⟩ := more.resolve_right (fun no => no.1 (cd_zero w ha am_refl))
    right
    rcases ih with ⟨io,jo⟩|⟨ni,D',A',g,b₀,t,Y,Z,B',W',ii,da,hg,ag,vw,ub,mt,box,ci,xZ,Bg⟩
    · have ae := am_rev ((rc_add_zero w io).mp (an_swap w step))
      have line := bk_scan_data (R':=BKStride Q e o G) w (fun _ => bk_stride w data)
        (fun _ => bk_column w data) hn
      obtain ⟨b',term'⟩ := line.1 e (count_one w) (am_one_live w)
      have uh := am_trans (unit b' term') (am_trans (line.2.2 e a b' b (count_one w)
        (am_one_live w) (am_rev ae) term' term) ((rc_add_zero w jo).mp (an_swap w jb)))
      obtain ⟨p,two⟩ := plus e e
      obtain ⟨d,next⟩ := plus p e
      obtain ⟨A'',xc⟩ := plus x c
      exact ⟨na,p,d,x,o,o,A'',c,c,V',(ag_rows w ae ae am_refl).mpr two,next,hx,
        bcr_three w hr rr lr ls ks uu two next,bo_inside w,(rc_add_zero w am_refl).mpr uh,
        am_zero_right w (cd_axis w hm),⟨o,rc_null am_refl,⟨c,hc,(zero c).1⟩,.inl am_refl⟩,
        am_move w (am_one_right w (cd_axis w hc)) am_refl (am_rev ae) am_refl,xc,an_swap w xc⟩
    obtain ⟨q,L',hq,qn,aq,Ln,read⟩ := bcr_quot w data hn nn ha
      ⟨i,hi,ni,an_swap w step⟩ term
    have hD := count_add w hi hi ii
    obtain ⟨d,aa⟩ := plus a a
    obtain ⟨p,dp⟩ := plus d e
    obtain ⟨two,ee⟩ := plus e e
    have Ad := defect_assoc w da ee (bp_grid w step step aa ii ee)
    obtain ⟨s',hs',qq⟩ := cd_mul w hq hq
    obtain ⟨T',_,kt⟩ := cd_mul w hk hs'
    obtain ⟨l',tc⟩ := plus T' c
    obtain ⟨J',mb,_⟩ := am_total w (cd_axis w hm) b
    have pay := prev q b s' T' l' J' hq qn read qq kt tc mb
    obtain ⟨g',W'',hg',Tg,ag',vw'⟩ := bcr_pay w ha (rc_succ hD da) (roc_live w hD da) hk hq hn
      aa Ad dp aq Ln qq kt sq ks uu hg ag vw
    obtain ⟨b',bb⟩ := plus b₀ b
    obtain ⟨t',mb',_⟩ := am_total w (cd_axis w hm) b'
    obtain ⟨B'',Bl⟩ := plus B' l'
    obtain ⟨Z',ca,_⟩ := am_total w (cd_axis w hc) a
    have Zc := ag_distrib w step ci (am_one_right w (cd_axis w hc)) ca
    obtain ⟨Y',Yc⟩ := plus Y c
    obtain ⟨A'',gc⟩ := plus g c
    have lc := bp_swap w Tg gc tc
    exact ⟨na,d,p,g',b',t',Y',Z',B'',W'',aa,dp,hg',ag',vw',az_rotate w ub bb jb,mb',
      be_plus w box pay (ag_distrib w bb mt mb mb') Bl,ca,az_rotate w xZ Zc Yc,
      defect_assoc w Bl lc (az_rotate w Bg gc Yc)⟩
  obtain ⟨_,_,_,g,b,t,Y,Z,B',_,_,_,hg,_,_,ub,mt,box,ci,xZ,Bg⟩ :=
    result.resolve_left (fun no => nn no.1)
  have Yy := grp.single ((ag_rows w am_refl (am_congr w ci cn am_refl am_refl) am_refl).mp xZ) xz
  exact ⟨b,t,ub,mt,be_extent w ⟨g,hg,(ag_rows w am_refl am_refl Yy).mp Bg⟩ box⟩

#print axioms bcr_three
#print axioms bcr_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
