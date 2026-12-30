import BCnRange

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

theorem bcn_tri_up (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hn : rc_count Q e o n) (an : Within Q e o a n)
    (l : BCnT Q e o a u) (r : BCnT Q e o n v) : Within Q e o u v := by
  obtain ⟨b,hb,ab⟩ := an
  obtain ⟨y,_,bn⟩ := cd_mul w hb hn
  obtain ⟨z,hz,uz,_⟩ := bcn_tri_range w ha hb ab l r bn
  exact ⟨z,hz,uz⟩

theorem bcn_cube (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (sum : BCnC Q e o n x)
    (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s t) :
    rc_count Q e o x ∧ Within Q e o x t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨z,hz,oz,_,zt⟩ := bcn_range w (bo_sum_data w (bo_sum_data w (ba_ones w)))
    (rc_null am_refl) hn (zero n).1 (bo_start am_refl am_refl) sum
    (rc_null am_refl) (count_mul w hn hn nn) (am_zero_right w (cd_axis w hn)) ns
    (fun i f hi _ _ it hit => by
      obtain ⟨j,_,ii⟩ := cd_mul w hi hi
      obtain ⟨hf,fj⟩ := bcn_tri w hi hit ii
      exact ⟨⟨f,hf,(zero f).1⟩,within_trans w fj (be_both w hi hn it ii nn)⟩)
  have zx := (rc_add_zero w am_refl).mp (an_swap w oz)
  obtain ⟨d,hd,zd⟩ := zt
  exact ⟨count_move w hz zx,d,hd,(ag_rows w zx am_refl am_refl).mp zd⟩

/-- The increase in the running sum of triangles over b indices
    differs from b times its last triangle by at most c b n, for b≤c. -/
theorem bcn_rectangle (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b n)
    (bc : Within Q e o b c)
    (old : BCnC Q e o a x) (new : BCnC Q e o n y)
    (tri : BCnT Q e o n t) (bt : am_mul Q e o b t z)
    (bn : am_mul Q e o b n u) (cu : am_mul Q e o c u v) :
    ∃ i, IntrinsicSum Q x i y ∧ BCnGap Q e o z i v := by
  have hn := count_add w ha hb ab
  obtain ⟨j,l⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) ha
  obtain ⟨s,_,aa⟩ := cd_mul w ha ha
  obtain ⟨r,_,nn⟩ := cd_mul w hn hn
  have hj := (bcn_tri w ha l aa).1
  have ht := (bcn_tri w hn tri nn).1
  obtain ⟨m,_,bj⟩ := cd_mul w hb hj
  obtain ⟨i,_,xi,mi,g,hg,ig⟩ := bcn_range w (bo_sum_data w (bo_sum_data w (ba_ones w)))
    ha hb ab old new hj ht bj bt (fun d q hd _ ad dn dq =>
      ⟨bcn_tri_up w ha hd ad l dq,bcn_tri_up w hd hn dn dq tri⟩)
  obtain ⟨p,hp,jp,pu⟩ := bcn_tri_range w ha hb ab l tri bn
  obtain ⟨q,_,bp⟩ := cd_mul w hb hp
  obtain ⟨k,_,bu⟩ := cd_mul w hb (count_mul w hb hn bn)
  obtain ⟨p₁,iq⟩ := (an_group w).reversible.toProbeSum.total i q
  have gq := be_skip w (an_swap w ig) (an_swap w iq)
    (bds_harmonic_add w mi (bo_inside w) (ag_distrib w jp bj bp bt) iq)
  have qv := within_trans w (be_mono w hb pu bp bu)
    (be_mono w (count_mul w hb hn bn) bc
      (aq_comm w bu (cd_axis w (count_mul w hb hn bn)))
      (aq_comm w cu (cd_axis w (count_mul w hb hn bn))))
  exact ⟨i,xi,g,ig,g,hg,within_trans w gq qv,.inl am_refl⟩

#print axioms bcn_tri_up
#print axioms bcn_cube
#print axioms bcn_rectangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
