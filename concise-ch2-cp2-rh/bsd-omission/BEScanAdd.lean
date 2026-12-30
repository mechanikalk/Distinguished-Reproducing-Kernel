import BEBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G H I : X → X → Prop}
variable {e o f n p a d x y z t i j k l X' Y Z T : X}

theorem be_scan_move (w : rw_marked Q e o f M D P) (rel : BEEq Q e o p a x y z t)
    (xi : SameRow Q x i) (yj : SameRow Q y j) (zk : SameRow Q z k) (tl : SameRow Q t l) :
    BEEq Q e o p a i j k l := by
  obtain ⟨b,c,r,pz,ay,xb,tc⟩ := rel
  exact ⟨b,c,r,am_move w pz am_refl zk am_refl,am_move w ay am_refl yj am_refl,
    (ag_rows w xi am_refl am_refl).mp xb,(ag_rows w tl am_refl am_refl).mp tc⟩

/-- Add two comparisons without changing the two multipliers. -/
theorem be_scan_add (w : rw_marked Q e o f M D P) (left : BEEq Q e o p a x y z t)
    (right : BEEq Q e o p a i j k l) (xi : IntrinsicSum Q x i X')
    (yj : IntrinsicSum Q y j Y) (zk : IntrinsicSum Q z k Z) (tl : IntrinsicSum Q t l T) :
    BEEq Q e o p a X' Y Z T := by
  obtain ⟨b,c,r,pz,ay,xb,tc⟩ := left
  obtain ⟨g,h,s,pk,aj,ig,lh⟩ := right
  obtain ⟨u,pu,_⟩ := am_total w (ad_axis w pz) Z
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w ay) Y
  obtain ⟨q,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  exact ⟨u,v,q,pu,av,bp_grid w xb ig rs xi (ag_distrib w zk pz pk pu),
    bp_grid w tc lh rs tl (ag_distrib w yj ay aj av)⟩

/-- Scan all four inputs with the same divisor test. A missed row
    leaves the four answers unchanged, and a hit adds one comparison. -/
theorem be_scan (w : rw_marked Q e o f M D P)
    (g : BOData Q e o G) (h : BOData Q e o H) (out : BOData Q e o I)
    (rp : Aligned Q e p) (ra : Aligned Q e a)
    (rel : ∀ n x y z t, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → I n t → BEEq Q e o p a x y z t)
    (read : BOScan Q e o F d n x) :
    ∃ y z t, BOScan Q e o G d n y ∧ BOScan Q e o H d n z ∧
      BOScan Q e o I d n t ∧ BEEq Q e o p a x y z t := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine read (fun b u => ∃ v r s, BOScan Q e o G d b v ∧ BOScan Q e o H d b r ∧
    BOScan Q e o I d b s ∧ BEEq Q e o p a u v r s) ?_ ?_
  · intro b u bo uo
    exact ⟨o,o,o,bo_start bo am_refl,bo_start bo am_refl,bo_start bo am_refl,
      o,o,o,am_zero_right w rp,am_zero_right w ra,
      (rc_add_zero w am_refl).mpr uo,(rc_add_zero w am_refl).mpr am_refl⟩
  rintro b c u v hb ⟨r,s,t,gr,hs,it,prev⟩ bc (⟨hit,i,ci,ui⟩|⟨miss,uv⟩)
  · have hc := rc_succ hb bc
    have nc := roc_live w hb bc
    obtain ⟨j,cj⟩ := g.1 c hc nc
    obtain ⟨k,ck⟩ := h.1 c hc nc
    obtain ⟨l,cl⟩ := out.1 c hc nc
    obtain ⟨R,rj⟩ := plus r j
    obtain ⟨S,sk⟩ := plus s k
    obtain ⟨T,tl⟩ := plus t l
    exact ⟨R,S,T,bo_next hb gr bc (.inl ⟨hit,j,cj,rj⟩),
      bo_next hb hs bc (.inl ⟨hit,k,ck,sk⟩),bo_next hb it bc (.inl ⟨hit,l,cl,tl⟩),
      be_scan_add w prev (rel c i j k l hc nc ci cj ck cl) ui rj sk tl⟩
  exact ⟨r,s,t,bo_next hb gr bc (.inr ⟨miss,am_refl⟩),
    bo_next hb hs bc (.inr ⟨miss,am_refl⟩),bo_next hb it bc (.inr ⟨miss,am_refl⟩),
    be_scan_move w prev uv am_refl am_refl am_refl⟩

theorem be_scan_sum (w : rw_marked Q e o f M D P)
    (g : BOData Q e o G) (h : BOData Q e o H) (out : BOData Q e o I)
    (rp : Aligned Q e p) (ra : Aligned Q e a)
    (rel : ∀ n x y z t, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → I n t → BEEq Q e o p a x y z t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (l : BOScan Q e o F o n x) (first : BOScan Q e o G o n y)
    (second : BOScan Q e o H o n z) (r : BOScan Q e o I o n t) :
    BEEq Q e o p a x y z t := by
  obtain ⟨i,j,k,gi,hj,ik,eq⟩ := be_scan w g h out rp ra rel l
  exact be_scan_move w eq am_refl
    ((bo_sum_data w g).2.2 n n i y hn nn am_refl gi first)
    ((bo_sum_data w h).2.2 n n j z hn nn am_refl hj second)
    ((bo_sum_data w out).2.2 n n k t hn nn am_refl ik r)

#print axioms be_scan_move
#print axioms be_scan_add
#print axioms be_scan
#print axioms be_scan_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
