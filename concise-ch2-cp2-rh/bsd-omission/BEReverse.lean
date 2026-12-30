import BEStart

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Move the eventual bound down by one count. The threshold need
    only cover two interpolations and the given small reading. -/
theorem be_improve (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e b) (db : IntrinsicSum Q d b p)
    (box : Box Q e o a d) (hk : rc_count Q e o k) (pk : am_mul Q e o p k j)
    (small : BEAfter Q e o G j e) (hs : rc_count Q e o s) (ps : Within Q e o p s)
    (se : IntrinsicSum Q s e r) (old : BEAfter Q e o F k r) : BEAfter Q e o F k s := by
  have hr := rc_succ hs se
  have nr := roc_live w hs se
  have hj := count_mul w hp hk pk
  obtain ⟨l,_,pj⟩ := cd_mul w hp hj
  have stride := bk_stride w data hp np
  have first := be_later w data hp np hk hr pk old
  obtain ⟨i,hi,h1⟩ := first
  obtain ⟨m,hm,h2⟩ := be_later w stride hp np hj hr pj ⟨i,hi,h1⟩
  obtain ⟨q,hq,low⟩ := small
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,im⟩ := plus i m
  obtain ⟨t,vq⟩ := plus v q
  have hv := count_add w hi hm im
  refine ⟨t,count_add w hv hq vq,?_⟩
  intro n x hn nn tn orig
  have vn := within_trans w ⟨q,hq,vq⟩ tn
  obtain ⟨u,got⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  obtain ⟨y,f1⟩ := (bo_sum_data w (bo_sum_data w stride)).1 n hn nn
  obtain ⟨z,f2⟩ := (bo_sum_data w (bo_sum_data w (bk_stride w stride hp np))).1 n hn nn
  have eq := be_total w data out hp np ha rel hn nn orig f1 f2 got
  have hx := (bo_sum_data w (bo_sum_data w data)).2.1 n x hn nn orig
  exact be_tight w hp np hd two db box hk pk pj hr nr hs (.inr ⟨se,ps⟩) hn hx eq
    (low n u hn nn (within_trans w ⟨v,hv,an_swap w vq⟩ tn) got)
    (h1 n y hn nn (within_trans w ⟨m,hm,im⟩ vn) f1)
    (h2 n z hn nn (within_trans w ⟨i,hi,an_swap w im⟩ vn) f2)

/-- Invert a separated column on the original double totals. There
    is no hypothesis on their signs, initial bound or rate of decay. -/
theorem be_reverse (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ne : ¬ SameRow Q p e) (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e b) (db : IntrinsicSum Q d b p)
    (box : Box Q e o a d) (thin : BOThin Q e o G) : BOThin Q e o F := by
  refine (be_after w).mpr ?_
  intro m hm nm
  obtain ⟨k,hk,pm⟩ := cd_mul w hp hm
  obtain ⟨j,hj,pk⟩ := cd_mul w hp hk
  have small := (be_after w).mp thin j hj (aq_live w pk np (aq_live w pm np nm))
  obtain ⟨r,hr,start⟩ := be_start w data out hp np ne ha rel hd two db box hk pk small
  have finish : ∀ s, IntrinsicSum Q r p s → BEAfter Q e o F k s → BEAfter Q e o F k p := by
    refine rc_induct hr (fun i => ∀ s, IntrinsicSum Q i p s →
      BEAfter Q e o F k s → BEAfter Q e o F k p) ?_ ?_
    · rintro i io s ip ⟨q,hq,tail⟩
      have sp := am_rev ((rc_add_zero w io).mp (an_swap w ip))
      exact ⟨q,hq,fun n u hn nn qn obs => be_more w hn
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr sp⟩ (tail n u hn nn qn obs)⟩
    intro i l hi ih il s lp old
    obtain ⟨v,ip⟩ := (an_group w).reversible.toProbeSum.total i p
    have ve := (rc_add_step w il (an_swap w ip)).mp (an_swap w lp)
    exact ih v ip (be_improve w data out hp np ha rel hd two db box hk pk small
      (count_add w hi hp ip) ⟨i,hi,an_swap w ip⟩ ve old)
  obtain ⟨s,rp⟩ := (an_group w).reversible.toProbeSum.total r p
  obtain ⟨q,hq,tail⟩ := finish s rp (start s rp)
  refine ⟨q,hq,?_⟩
  intro n u hn nn qn read
  exact be_reduce w hp np hm (count_one w) hn
    ((bo_sum_data w (bo_sum_data w data)).2.1 n u hn nn read)
    pm (am_one_right w (cd_axis w hp)) (tail n u hn nn qn read)

#print axioms be_improve
#print axioms be_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
