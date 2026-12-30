import BZkReturn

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
variable {E₀ : X → Prop}

/-- Test the original width at a given radius and keep both coefficients
    inside the very same box. -/
def BHwFits (Q : X → X → Prop) (e o A B p r : X) : Prop :=
  Box Q e o A r ∧ Box Q e o B r ∧ BCeWide Q e o r p

theorem bhw_move (w : rw_marked Q e o f M D P)
    (pq : SameRow Q p q) (ok : BHwFits Q e o A B p r) :
    BHwFits Q e o A B q r := by
  obtain ⟨ar,br,rp,d,s,j,k,t,l,rr,rs,rj,sj,kk,tp,dd,lp⟩ := ok
  have le' : Within Q e o p q := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr pq⟩
  exact ⟨ar,br,bh_up w rp le',d,s,j,k,t,l,rr,rs,rj,sj,kk,bh_up w tp le',dd,bh_up w lp le'⟩

theorem bhw_radius (w : rw_marked Q e o f M D P)
    (rs : SameRow Q r s) (ok : BHwFits Q e o A B p r) :
    BHwFits Q e o A B p s := by
  obtain ⟨ar,br,rp,q,a,j,k,t,l,rr,rq,ra,aj,kk,tp,qq,lp⟩ := ok
  have le' : Within Q e o r s := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr rs⟩
  have ge' : Within Q e o s r := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev rs)⟩
  exact ⟨be_extent w le' ar,be_extent w le' br,bh_then w ge' rp,q,a,j,k,t,l,
    am_move w rr rs rs am_refl,am_move w rq rs am_refl am_refl,
    am_move w ra rs am_refl am_refl,aj,kk,tp,qq,lp⟩

theorem bhw_box (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hr : rc_count Q e o r) :
    Box Q e o A r ∨ ¬ Box Q e o A r := by
  obtain ⟨u,au⟩ := (an_group w).reversible.onto A o
  rcases bds_bound w hA hr with ra|ar
  · exact .inr (fun box => read_no_back w ra (bk_upper w box))
  rcases bds_bound w (whole_neg w hA au) hr with ru|ur
  · exact .inr (fun box => read_no_back w ru (bk_upper w (be_neg w au box)))
  exact .inl (bds_box w hA au ar ur)

/-- All readings of the width use the same two upper comparisons. -/
theorem bhw_wide (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hr : rc_count Q e o r) :
    BCeWide Q e o r p ∨ ¬ BCeWide Q e o r p := by
  rcases bds_bound w (.inl hp) hr with rp|pr
  · obtain ⟨q,hq,rr⟩ := cd_mul w hr hr
    obtain ⟨s,hs,rq⟩ := cd_mul w hr hq
    obtain ⟨j,hj,rs⟩ := cd_mul w hr hs
    obtain ⟨k,sj⟩ := (an_group w).reversible.toProbeSum.total s j
    have hk := count_add w hs hj sj
    obtain ⟨t,kk⟩ := (an_group w).reversible.toProbeSum.total k k
    obtain ⟨l,qq⟩ := (an_group w).reversible.toProbeSum.total q q
    have bounds : BCeWide Q e o r p → Smaller Q e o t p ∧ Smaller Q e o l p := by
      rintro ⟨_,q',s',j',k',t',l',rr',rq',rs',sj',kk',tp',qq',lp'⟩
      have Qq := am_congr w rr rr' am_refl am_refl
      have Ss := am_congr w rq rq' am_refl Qq
      have Jj := am_congr w rs rs' am_refl Ss
      have Kk := (an_group w).single ((ag_rows w Ss Jj am_refl).mp sj) sj'
      have Tt := (an_group w).single ((ag_rows w Kk Kk am_refl).mp kk) kk'
      have Ll := (an_group w).single ((ag_rows w Qq Qq am_refl).mp qq) qq'
      exact ⟨bh_then w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr Tt⟩ tp',
        bh_then w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr Ll⟩ lp'⟩
    rcases bds_bound w (.inl hp) (count_add w hk hk kk) with tp|pt
    · rcases bds_bound w (.inl hp) (count_add w hq hq qq) with lp|pl
      · exact .inl ⟨rp,q,s,j,k,t,l,rr,rq,rs,sj,kk,tp,qq,lp⟩
      exact .inr (fun hit => read_no_back w (bounds hit).2 pl)
    exact .inr (fun hit => read_no_back w (bounds hit).1 pt)
  exact .inr (fun hit => read_no_back w hit.1 pr)

theorem bhw_fits (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : rc_count Q e o p)
    (hr : rc_count Q e o r) :
    BHwFits Q e o A B p r ∨ ¬ BHwFits Q e o A B p r := by
  rcases bhw_box w hA hr with ar|miss
  · rcases bhw_box w hB hr with br|miss
    · rcases bhw_wide w hp hr with wide|miss
      · exact .inl ⟨ar,br,wide⟩
      exact .inr (fun hit => miss hit.2.2)
    exact .inr (fun hit => miss hit.2.1)
  exact .inr (fun hit => miss hit.1)

#print axioms BHwFits
#print axioms bhw_move
#print axioms bhw_radius
#print axioms bhw_box
#print axioms bhw_wide
#print axioms bhw_fits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
