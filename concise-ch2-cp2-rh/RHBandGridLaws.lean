import RHBandGrid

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

/-- The rank k vanishes precisely at the corner (0,l). Here even the
    determinant label a vanishes. This statement concerns labels only. -/
theorem band_corner (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (cell : BandCell Q e o l r s u v) (lab : BandLabel Q r v a k) :
    (k = o ↔ r = o ∧ s = l) ∧ (k = o → a = o) := by
  obtain ⟨hr,hs,_,hv,_,sv⟩ := cell
  obtain ⟨d,vv,da,rv⟩ := lab
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have nulls (eq : k = o) : SameRow Q r o ∧ SameRow Q v o :=
    ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hv) (eq ▸ rv)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro eq
    obtain ⟨ro,vo⟩ := nulls eq
    exact ⟨pin (rw_exact pin (am_null w)) ro,
      (pin (rw_exact pin (am_star_axis w (rc_self w hs))) (am_rev ((rc_add_zero w vo).mp sv))).symm⟩
  · rintro ⟨ro,sl⟩
    have er : SameRow Q r o := by cases ro; exact am_refl
    have ls : SameRow Q l s := by cases sl; exact am_refl
    have vo := (an_group w).cancel sv (zero s).2 ls
    exact pin (rw_exact pin (am_null w))
      (am_trans (am_rev ((rc_add_zero w vo).mp rv)) er)
  intro eq
  obtain ⟨ro,vo⟩ := nulls eq
  have dz := am_trans (am_rev ((rc_add_zero w vo).mp vv)) vo
  exact pin (rw_exact pin (am_null w))
    (am_trans ((rc_add_zero w dz).mp (an_swap w da)) ro)

theorem band_origin (w : rw_marked Q e o f M D P) (hl : rc_count Q e o l) :
    BandCell Q e o l o l l o ∧ BandLabel Q o o o o ∧ CentralWeight Q o o o := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).2
  exact ⟨⟨rc_null am_refl,hl,hl,rc_null am_refl,(zero l).1,(zero l).2⟩,
    ⟨o,oo,oo,oo⟩,o,oo,oo⟩

/-- For each grid cell write x = r+s-l as an internal signed count.
    The central weight is multiplication of x by the same recovered three. -/
theorem band_read (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e m) (me : IntrinsicSum Q m e n)
    (cell : BandCell Q e o l r s u v) (lab : BandLabel Q r v a k)
    (weight : CentralWeight Q a k z) :
    Whole Q e o a ∧ rc_count Q e o k ∧ Whole Q e o z ∧
      ∃ x t, Whole Q e o x ∧ IntrinsicSum Q r s t ∧ IntrinsicSum Q l x t ∧ am_mul Q e o n x z := by
  obtain ⟨hr,_,_,hv,_,sv⟩ := cell
  obtain ⟨ha,hk⟩ := band_label_counts w hr hv lab
  obtain ⟨x,_,_,vx,xx,yx⟩ := band_weight w lab weight
  obtain ⟨t,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  have hx := band_whole w hr hv vx
  exact ⟨ha,hk,whole_add w (whole_add w hx hx xx) hx yx,x,t,hx,rs,
    defect_assoc w sv vx (an_swap w rs),band_triple w ee me xx yx⟩

/-- Reflection (r,s) ↦ (l-s,l-r) exchanges r and v. It keeps k,
    sends the determinant label to -a-k and negates central weight. -/
theorem band_dual (w : rw_marked Q e o f M D P)
    (lab : BandLabel Q r v a k) (weight : CentralWeight Q a k z) :
    ∃ b t d, BandLabel Q v r b k ∧ CentralWeight Q b k t ∧
      IntrinsicSum Q a b d ∧ IntrinsicSum Q d k o ∧ IntrinsicSum Q z t o := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨x,_,va,vx,xx,px⟩ := band_weight w lab weight
  obtain ⟨_,_,_,rv⟩ := lab
  obtain ⟨c,rr⟩ := add r r
  obtain ⟨b,cb⟩ := g.reversible.onto c v
  obtain ⟨i,bb⟩ := add b b
  obtain ⟨t,ik⟩ := add i k
  have other : BandLabel Q v r b k := ⟨c,rr,cb,an_swap w rv⟩
  have wt : CentralWeight Q b k t := ⟨i,bb,ik⟩
  obtain ⟨y,_,rb,ry,yy,qy⟩ := band_weight w other wt
  obtain ⟨_,xy⟩ := add x y
  have eq := g.cancel (az_rotate w vx xy ry) (g.reversible.toProbeSum.zero g.origin v).2 am_refl
  have neg := (ag_rows w am_refl am_refl eq).mp xy
  obtain ⟨d,ab⟩ := add a b
  have kd := raq_medial w va rb (an_swap w rv) ab neg
  exact ⟨b,t,d,other,wt,ab,an_swap w kd,raq_neg_add w (raq_neg_add w neg neg xx yy) neg px qy⟩

/-- Arithmetic of the scalar-band grid. No claim about the existence or
    decomposition of an external representation enters this law. -/
def GridLaws (Q : X → X → Prop) (e o : X) :=
  ∃ m n, IntrinsicSum Q e e m ∧ IntrinsicSum Q m e n ∧ ro_positive Q e o n ∧
  (∀ l, rc_count Q e o l → BandCell Q e o l o l l o ∧ BandLabel Q o o o o ∧ CentralWeight Q o o o) ∧
  (∀ l r s, (∃ u v, BandCell Q e o l r s u v) ↔
    rc_count Q e o r ∧ rc_count Q e o s ∧ Within Q e o r l ∧ Within Q e o s l) ∧
  ∀ l r s u v, BandCell Q e o l r s u v →
    BandCell Q e o l v u s r ∧
    (∃ a k z, BandLabel Q r v a k ∧ CentralWeight Q a k z) ∧
    ∀ a k, BandLabel Q r v a k →
      (∀ b j, BandLabel Q r v b j → a = b ∧ k = j) ∧
      (∀ i b p j, BandCell Q e o l i b p j → BandLabel Q i j a k → r = i ∧ s = b) ∧
      ((k = o ↔ r = o ∧ s = l) ∧ (k = o → a = o)) ∧
      ∀ z, CentralWeight Q a k z →
        (Whole Q e o a ∧ rc_count Q e o k ∧ Whole Q e o z ∧
          ∃ x t, Whole Q e o x ∧ IntrinsicSum Q r s t ∧ IntrinsicSum Q l x t ∧ am_mul Q e o n x z) ∧
        ∃ b t d, BandLabel Q v r b k ∧ CentralWeight Q b k t ∧
          IntrinsicSum Q a b d ∧ IntrinsicSum Q d k o ∧ IntrinsicSum Q z t o

theorem grid_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    GridLaws Q e o := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ee⟩ := add e e
  obtain ⟨n,me⟩ := add m e
  refine ⟨m,n,ee,me,three_positive w ee me,fun _ => band_origin w,
    fun _ _ _ => band_cell_iff,?_⟩
  intro l r s u v cell
  refine ⟨band_flip w cell,band_label_total w r v,?_⟩
  intro a k lab
  refine ⟨fun _ _ => band_label_unique w pin cell.1 cell.2.2.2.1 lab,
    fun _ _ _ _ other right => band_injective w pin cell lab right other.2.2.2.2.2,
    band_corner w pin cell lab,?_⟩
  intro z weight
  exact ⟨band_read w ee me cell lab weight,band_dual w lab weight⟩

#print axioms band_corner
#print axioms band_origin
#print axioms band_read
#print axioms band_dual
#print axioms GridLaws
#print axioms grid_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
