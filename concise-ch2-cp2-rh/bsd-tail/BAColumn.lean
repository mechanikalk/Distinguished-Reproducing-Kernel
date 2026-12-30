import BACharge
import BATriangle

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

/-- Each negative entry of the filtered row is paid for by the same
    original entry. The factor d is supplied by its spacing. -/
theorem ba_column (w : rw_marked Q e o f M D P)
    (filter : ∀ d x y, F d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hit : BACharge Q e o F l d v) (term : BLAt Q e o (BAOnes Q e) G n d r)
    (lr : am_mul Q e o l r a) (sv : am_mul Q e o s v b) (ab : IntrinsicSum Q a b c) :
    rc_count Q e o c := by
  obtain ⟨hv,x,dx,sign⟩ := hit
  obtain ⟨y,t,dy,atN,yt⟩ := term
  obtain ⟨ht,u,dt,us⟩ := ba_triangle w hd nd hn nn atN
  have hb := count_mul w (count_mul w hn hn nn) hv sv
  rcases filter d x y dx dy with yo|yx
  · have ro' := (am_zero w yt).mpr (.inl yo)
    exact count_add w (rc_null ((am_zero w lr).mpr (.inr ro'))) hb ab
  have xt := am_move w yt yx am_refl am_refl
  rcases sign with ⟨hx,_⟩|⟨p,q,lx,dv,pq⟩
  · exact count_add w (count_mul w hl (count_mul w hx ht xt) lr) hb ab
  obtain ⟨z,uv,_⟩ := am_total w (cd_axis w (count_mul w hd ht dt)) v
  have tq := bhc_assoc w (aq_comm w dt (cd_axis w ht)) dv uv
  have pt := am_compose w lx xt lr
  have az := ag_distrib w pq (aq_comm w pt (cd_axis w ht)) tq
    (am_zero_right w (cd_axis w ht))
  obtain ⟨i,hi,zi⟩ := be_mono w hv us (aq_comm w uv (cd_axis w hv)) (aq_comm w sv (cd_axis w hv))
  exact count_move w hi ((rc_add_zero w am_refl).mp (an_swap w (defect_assoc w az zi ab)))

/-- The starting comparison is preserved when the two scans advance
    at the same index. -/
theorem ba_extend (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hs : rc_count Q e o s)
    (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c)
    (old : ∃ p q t, am_mul Q e o l x p ∧ am_mul Q e o s a q ∧
      IntrinsicSum Q p q t ∧ Within Q e o u t)
    (inc : ∀ p q t, am_mul Q e o l y p → am_mul Q e o s b q →
      IntrinsicSum Q p q t → rc_count Q e o t) :
    ∃ p q t, am_mul Q e o l z p ∧ am_mul Q e o s c q ∧
      IntrinsicSum Q p q t ∧ Within Q e o u t := by
  obtain ⟨p,q,t,lx,sa,pq,ut⟩ := old
  obtain ⟨i,ly,_⟩ := am_total w (cd_axis w hl) y
  obtain ⟨j,sb,_⟩ := am_total w (cd_axis w hs) b
  obtain ⟨r,lz,_⟩ := am_total w (cd_axis w hl) z
  obtain ⟨d,sc,_⟩ := am_total w (cd_axis w hs) c
  obtain ⟨v,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨g,tv⟩ := (an_group w).reversible.toProbeSum.total t v
  exact ⟨r,d,g,lz,sc,bp_grid w pq ij tv (ag_distrib w xy lx ly lz)
    (ag_distrib w ab sa sb sc),within_trans w ut ⟨v,inc i j v ly sb ij,tv⟩⟩

#print axioms ba_column
#print axioms ba_extend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
