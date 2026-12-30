import OPImageChoice

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The first new generator can be prescribed, including a root z.
    The reverse direction uses just one transferred observation.
    No list of earlier immediate images occurs in the test. -/
theorem op_image_prescribe (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e p) (hq : rc_count Q e o q) (pq : Smaller Q e o p q)
    (hz : rc_count Q e o z) (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s) :
    (CountCover Q e o q ∧ CountDvd Q e o q s) ↔
    ∀ m, rc_count Q e o m →
      ∃ y b n t, rc_count Q e o y ∧ Smaller Q e o x y ∧ Smaller Q e o m y ∧
        am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧ rc_count Q e o t ∧
        am_mul Q e o p t n ∧ CountDvd Q e o q t ∧ CongruentCount Q e o q y z ∧
        ∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Smaller Q e o d q →
          CongruentCount Q e o d x y ∧ CongruentCount Q e o d p n ∧
          CongruentCount Q e o d t e ∧ (CountDvd Q e o d p ↔ CountDvd Q e o d n) := by
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have np := roc_live w ha ae
  have nq : ¬ SameRow Q q o := by
    obtain ⟨j,hj,_,pj⟩ := id pq
    exact fun qo => np (ro_proper w (roc_nonnegative w hp)
      (roc_nonnegative w hj) ((ag_rows w am_refl am_refl qo).mp pj)).1
  have qe : ¬ SameRow Q q e := fun eq => read_no_back w pq
    ⟨a,ha,(ag_rows w (am_rev eq) am_refl am_refl).mp (an_swap w ae)⟩
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · rintro ⟨cover,qs⟩ m hm
    obtain ⟨l,h,y,hl,pl,xh,hy,xy,my,yz,all⟩ := op_image_choice w hx hz hp np hq nq cover pq hm
    obtain ⟨b,_,yy⟩ := cd_mul w hy hy
    obtain ⟨n,be⟩ := plus b e
    obtain ⟨i,sum⟩ := plus x y
    obtain ⟨v,hv,li⟩ := cd_mul w hl (count_add w hx hy sum)
    obtain ⟨t,ve⟩ := plus v e
    have ht := rc_succ hv ve
    have pt := op_shift_factor w hx xx ae hl pl xh yy be sum li ve
    have ns := residue_add_right w hq nq (residue_mul w hq nq yz yz yy zz) (count_one w) be ce
    have qn := residue_dvd_transport w hq (residue_symm ns) qs
    have qp : ¬ CountDvd Q e o q p := fun hit => read_no_back w pq (divisor_within w hq np hit)
    exact ⟨y,b,n,t,hy,xy,my,yy,be,ht,pt,op_image_cancel w hq cover hp qp pt ht qn,yz,
      fun d hd nd dq => op_shift_residues w hx xx ae hl pl xh yy be sum li ve hd nd (all d hd nd dq)⟩
  intro many
  obtain ⟨y,b,n,t,_,_,_,yy,be,ht,pt,qt,yz,all⟩ := many o (rc_null am_refl)
  have ns := residue_add_right w hq nq (residue_mul w hq nq yz yz yy zz) (count_one w) be ce
  have qn := cd_trans w qt ⟨p,hp,aq_comm w pt (cd_axis w ht)⟩
  refine ⟨⟨count_image_inside w hq,fun top => qe ((count_image_top w hq).mp top),?_⟩,
    residue_dvd_transport w hq ns qn⟩
  intro d hd sub
  have dq := (count_image_order w hq).mpr sub
  have nd : ¬ SameRow Q d o := by
    obtain ⟨_,_,prod⟩ := dq
    exact fun do' => nq ((am_zero w prod).mpr (.inl do'))
  rcases op_bound w hq hd with qd|small
  · have eq := count_bound_antisymm w (divisor_within w hd nq dq) qd
    exact .inl (fun {_} hit => cd_move w hit eq am_refl)
  obtain ⟨i,hi,di⟩ := residue_dvd_transport w hd (all d hd nd small).2.2.1 (cd_trans w dq qt)
  exact .inr ((count_image_top w hd).mpr (factor_one w hd hi di).1)

#print axioms op_image_prescribe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
