import BECost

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

/-- A single count suffices on a finite prefix, even if the reading
    changes sign many times. -/
theorem be_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hb : rc_count Q e o b) :
    ∃ r, rc_count Q e o r ∧ ∀ n u, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o n b → BOTotal Q e o F n u → BEBox Q e o k r n u := by
  have out := bo_sum_data w (bo_sum_data w data)
  refine rc_induct hb (fun i => ∃ r, rc_count Q e o r ∧
    ∀ n u, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n i →
      BOTotal Q e o F n u → BEBox Q e o k r n u) ?_ ?_
  · intro i io
    refine ⟨o,rc_null am_refl,?_⟩
    rintro n _ hn nn ⟨a,ha,na⟩ _
    exact (nn (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl io).mp na)).1).elim
  rintro i j hi ⟨r,hr,all⟩ ij
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨v,read⟩ := out.1 j hj nj
  obtain ⟨y,kv,_⟩ := am_total w (cd_axis w hk) v
  obtain ⟨a,ha,box⟩ : ∃ a, rc_count Q e o a ∧ Box Q e o y a := by
    rcases whole_mul w (.inl hk) (out.2.1 j v hj nj read) kv with hy|⟨a,ha,ay⟩
    · exact ⟨y,hy,be_self w hy⟩
    exact ⟨a,ha,a,ha,bo_inside w,.inr ay⟩
  obtain ⟨s,ra⟩ := (an_group w).reversible.toProbeSum.total r a
  refine ⟨s,count_add w hr ha ra,?_⟩
  intro n u hn nn bound obs
  rcases hs_row_cases w n j with eq|ne
  · obtain ⟨d,hd,sq⟩ := cd_mul w hn hn
    obtain ⟨z,_,ad⟩ := cd_mul w ha hd
    have az := be_mono w ha (be_pos w hd (aq_live w sq nn nn))
      (am_one_right w (cd_axis w ha)) ad
    have uv := out.2.2 n j u v hn nn eq obs read
    exact be_more w hn ⟨r,hr,an_swap w ra⟩
      ⟨y,d,z,am_move w kv am_refl (am_rev uv) am_refl,sq,ad,be_extent w az box⟩
  exact be_more w hn ⟨a,ha,ra⟩ (all n u hn nn (bqh_back w ij bound ne) obs)

/-- Start the contraction without assuming any growth bound on F.
    The threshold on G covers all later rows by descent. -/
theorem be_start (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (out : BOData Q e o G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (ne : ¬ SameRow Q p e) (ha : Whole Q e o a) (rel : BEFilter Q e o p a F G)
    (hd : rc_count Q e o d) (two : IntrinsicSum Q e e b) (db : IntrinsicSum Q d b p)
    (box : Box Q e o a d) (hk : rc_count Q e o k) (pk : am_mul Q e o p k j)
    (small : BEAfter Q e o G j e) :
    ∃ r, rc_count Q e o r ∧ ∀ s, IntrinsicSum Q r p s → BEAfter Q e o F k s := by
  obtain ⟨m,hm,low⟩ := small
  obtain ⟨r,hr,early⟩ := be_prefix w data hk hm
  refine ⟨r,hr,?_⟩
  intro s rs
  have hs := count_add w hr hp rs
  have ns := fun so => np (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hp)
    ((ag_rows w am_refl am_refl so).mp rs)).2
  have src := bo_sum_data w (bo_sum_data w data)
  have stride := bk_stride w data hp np
  obtain ⟨l,_,pj⟩ := cd_mul w hp (count_mul w hp hk pk)
  refine ⟨o,rc_null am_refl,?_⟩
  intro n x hn _ _ orig
  refine row_count_descent w (fun i => ∀ u, BOTotal Q e o F i u →
    BEBox Q e o k s i u) ?_ hn x orig
  intro i hi ih u read
  rcases hs_row_cases w i o with io|ni
  · exact be_blank w hk hs io read
  obtain ⟨a',ha',im|mi⟩ := rc_distance w hi hm
  · exact be_more w hi ⟨p,hp,rs⟩ (early i u hi ni ⟨a',ha',im⟩ read)
  obtain ⟨t,got⟩ := (bo_sum_data w (bo_sum_data w out)).1 i hi ni
  obtain ⟨y,f1⟩ := (bo_sum_data w (bo_sum_data w stride)).1 i hi ni
  obtain ⟨z,f2⟩ := (bo_sum_data w (bo_sum_data w (bk_stride w stride hp np))).1 i hi ni
  have eq := be_total w data out hp np ha rel hi ni read f1 f2 got
  have pair := be_short w data hp np ne hk hs pk pj hi ni
    (fun n v hn lt => ih n hn lt v) f1 f2
  exact be_tight w hp np hd two db box hk pk pj hs ns hs (.inl am_refl)
    hi (src.2.1 i u hi ni read) eq (low i t hi ni ⟨a',ha',mi⟩ got) pair.1 pair.2

#print axioms be_prefix
#print axioms be_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
