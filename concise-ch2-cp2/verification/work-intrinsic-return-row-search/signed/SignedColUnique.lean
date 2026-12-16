import SignedColRich

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Suppose two columns contain two different rows x and y.
    A different parallel copy of the first column must miss the
    second. Otherwise the common contact z can be moved along its
    ray onto the first column. The two names obtained that way
    would be both distinct and on one line with x. -/
theorem hs_col_miss (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (diff : ¬ SameRow Q x y) (xk : Q x k) (yk : Q y k) (xl : Q x l) (yl : Q y l)
    (nv : ¬ Origin Q v) (kv : Aligned Q k v) (apart : ¬ SameRow Q k v) :
    ¬ ∃ z, Q v z ∧ Q l z := by
  rintro ⟨z,vz,lz⟩
  have nk : ¬ Origin Q k := fun h => h _ (s.1 _ _ xk)
  have none (t : X) (tk : Q t k) (tv : Q t v) : False :=
    apart (ge_touch kv (s.1 _ _ tk) (s.1 _ _ tv))
  have zl := s.1 _ _ lz
  have zv := s.1 _ _ vz
  obtain ⟨_,_,p,vk⟩ := hs_shift_orbit s nv nk (total_aligned_flip kv)
  obtain ⟨w,zw⟩ := p.2.1.1 z
  have wk := s.1 _ _ ((p.2.2 vk zw).mp vz)
  have col := hs_col_pencil s hom diff (.inr ⟨l,xl,yl,zl⟩) (.inr ⟨k,xk,yk,wk⟩)
  rcases hs_col_read.mp col with ⟨xz,_⟩|⟨t,_,zt,wt⟩
  · exact none z ((ge_touch xz xl zl k).mp xk) zv
  exact none z ((ge_touch (p.2.1.aligned zw) zt wt k).mpr wk) zv

theorem hs_col_unique (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (diff : ¬ SameRow Q x y) (xk : Q x k) (yk : Q y k) (xl : Q x l) (yl : Q y l) :
    SameRow Q k l := by
  have nk : ¬ Origin Q k := fun h => h _ (s.1 _ _ xk)
  obtain ⟨v,nv,kv,apart⟩ := hs_col_rich s hom nk
  have vl := rw_align (.inr (hs_col_miss s hom diff xk yk xl yl nv kv apart))
  exact ge_touch (hs_col_join s nv kv vl) (s.1 _ _ xk) (s.1 _ _ xl)

/-- The observable triple through two different rows recovers
    their whole line, including its missing readings. -/
theorem hs_col_line (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (nk : ¬ Origin Q k) (diff : ¬ SameRow Q x y) (xy : Same Q k x y) :
    hs_col Q x y z ↔ Same Q k x z := by
  refine ⟨?_,fun xz => (hs_col_iff s).mpr ⟨k,nk,xy,xz⟩⟩
  intro triple
  rcases hs_shift_test s nk x with ⟨t,r,xt⟩|qx
  · have yt := (xy t r).mp xt
    rcases hs_col_read.mp triple with ⟨al,_⟩|⟨u,xu,yu,zu⟩
    · exact (diff (ge_touch al xt yt)).elim
    have tu := hs_col_unique s hom diff xt yt xu yu
    have zt := (rw_column s.1 tu).mpr zu
    obtain ⟨_,_,p,kt⟩ := hs_shift_orbit s nk (fun h => h _ (s.1 _ _ xt)) (rw_align r)
    exact rsl_read s.1 (rb_shift_back p) kt (rb_shift_meet s.1 xt zt)
  have qy := hs_col_silent qx xy
  rcases hs_col_read.mp triple with ⟨_,xz,yz⟩|⟨u,xu,yu,_⟩
  · rcases hs_col_status s x with blank|nx
    · have ny : ¬ Origin Q y := fun h => diff (hs_shift_blank blank h)
      exact hs_col_equal qx (hs_col_right s qy ny yz)
    exact hs_col_equal qx (hs_col_right s qx nx xz)
  exact (diff (ge_touch (hs_col_quiet s nk qx qy) xu yu)).elim

theorem hs_col_pair (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x) (nk : ¬ Origin Q k) (x : X) :
    ∃ a b, ¬ SameRow Q a b ∧ Same Q k x a ∧ Same Q k x b := by
  rcases hs_shift_test s nk x with ⟨t,r,xt⟩|qx
  · have nt : ¬ Origin Q t := fun h => h _ (s.1 _ _ xt)
    obtain ⟨a,ta,hit⟩ := hs_col_axis s nt
    obtain ⟨p,_,_,tp,off⟩ := hs_col_perp s nt
    obtain ⟨b,tb,pb⟩ := hs_col_meet s hom off
    have ab : ¬ SameRow Q a b := by
      intro row
      have na : ¬ Origin Q a := fun z => z _ (s.1 _ _ hit)
      have al := hs_col_join s na ta (rw_line.mp (.inl row))
      obtain ⟨v,rv,pv⟩ := rw_hit s.1 (rw_line.mpr al) pb
      exact tp v rv pv
    obtain ⟨_,_,h,kt⟩ := hs_shift_orbit s nk nt (rw_align r)
    exact ⟨a,b,ab,rsl_read s.1 (rb_shift_back h) kt (rb_shift_meet s.1 xt (s.1 _ _ hit)),
      rsl_read s.1 (rb_shift_back h) kt (rb_shift_meet s.1 xt (s.1 _ _ tb))⟩
  obtain ⟨a,na,_,ka,_⟩ := hs_col_perp s nk
  exact ⟨o,a,fun row => na (fun t h => s.2.1 t ((row t).mpr h)),
    hs_col_equal qx (fun t _ => s.2.1 t),hs_col_equal qx ka⟩

#print axioms hs_col_miss
#print axioms hs_col_unique
#print axioms hs_col_line
#print axioms hs_col_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
