import RHCentral
import RHSignedMinor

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

/-- A square of internal count labels. The complements u,v certify the
    two upper bounds without introducing subtraction on the carrier. -/
def BandCell (Q : X → X → Prop) (e o l r s u v : X) :=
  rc_count Q e o r ∧ rc_count Q e o s ∧ rc_count Q e o u ∧ rc_count Q e o v ∧
    IntrinsicSum Q r u l ∧ IntrinsicSum Q s v l

/-- The two label readings a = r - 2v and k = r + v. -/
def BandLabel (Q : X → X → Prop) (r v a k : X) :=
  ∃ d, IntrinsicSum Q v v d ∧ IntrinsicSum Q d a r ∧ IntrinsicSum Q r v k

theorem band_cell_iff :
    (∃ u v, BandCell Q e o l r s u v) ↔
      rc_count Q e o r ∧ rc_count Q e o s ∧ Within Q e o r l ∧ Within Q e o s l := by
  constructor
  · rintro ⟨u,v,hr,hs,hu,hv,ru,sv⟩
    exact ⟨hr,hs,⟨u,hu,ru⟩,⟨v,hv,sv⟩⟩
  rintro ⟨hr,hs,⟨u,hu,ru⟩,⟨v,hv,sv⟩⟩
  exact ⟨u,v,hr,hs,hu,hv,ru,sv⟩

theorem band_flip (w : rw_marked Q e o f M D P)
    (cell : BandCell Q e o l r s u v) : BandCell Q e o l v u s r := by
  obtain ⟨hr,hs,hu,hv,ru,sv⟩ := cell
  exact ⟨hv,hu,hs,hr,an_swap w sv,an_swap w ru⟩

theorem band_whole (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hv : rc_count Q e o v) (va : IntrinsicSum Q v a r) :
    Whole Q e o a := by
  obtain ⟨b,vb⟩ := (an_group w).reversible.onto v o
  exact whole_sub w hr hv vb (ro_back w (an_swap w va) vb)

theorem band_label_counts (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hv : rc_count Q e o v) (lab : BandLabel Q r v a k) :
    Whole Q e o a ∧ rc_count Q e o k := by
  obtain ⟨_,vv,da,rv⟩ := lab
  exact ⟨band_whole w hr (count_add w hv hv vv) da,count_add w hr hv rv⟩

theorem band_label_total (w : rw_marked Q e o f M D P) (r v : X) :
    ∃ a k z, BandLabel Q r v a k ∧ CentralWeight Q a k z := by
  have g := (an_group w).reversible
  obtain ⟨d,vv⟩ := g.toProbeSum.total v v
  obtain ⟨a,da⟩ := g.onto d r
  obtain ⟨k,rv⟩ := g.toProbeSum.total r v
  obtain ⟨t,aa⟩ := g.toProbeSum.total a a
  obtain ⟨z,tk⟩ := g.toProbeSum.total t k
  exact ⟨a,k,z,⟨d,vv,da,rv⟩,t,aa,tk⟩

theorem band_label_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hr : rc_count Q e o r) (hv : rc_count Q e o v)
    (left : BandLabel Q r v a k) (right : BandLabel Q r v b j) :
    a = b ∧ k = j := by
  obtain ⟨ha,hk⟩ := band_label_counts w hr hv right
  obtain ⟨_,vv,da,rv⟩ := left
  obtain ⟨_,vv',db,rv'⟩ := right
  have g := an_group w
  have eq := g.cancel ((ag_rows w (g.single vv vv') am_refl am_refl).mp da) db am_refl
  exact ⟨pin (rw_exact pin (am_star_axis w (whole_real w ha))) eq,
    pin (rw_exact pin (am_star_axis w (rc_self w hk))) (g.single rv rv')⟩

/-- Addition by itself three times agrees with multiplication by the
    positive three constructed from the recovered unit. -/
theorem band_triple (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e m) (me : IntrinsicSum Q m e n)
    (xx : IntrinsicSum Q x x d) (dx : IntrinsicSum Q d x z) : am_mul Q e o n x z := by
  obtain ⟨t,nt,_⟩ := am_total w (am_star_axis w (ro_self w (three_positive w ee me).1)) x
  have dt := ad_right w (an_group w) me ((ri_double w ee).mpr xx) am_one_left nt
  exact am_move w nt am_refl am_refl ((an_group w).single dt dx)

/-- Reading both labels recovers the two original indices. In particular
    the different cells of this square never have the same label pair. -/
theorem band_injective (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (cell : BandCell Q e o l r s u v)
    (left : BandLabel Q r v a k) (right : BandLabel Q i j a k)
    (other : IntrinsicSum Q b j l) : r = i ∧ s = b := by
  obtain ⟨hr,hs,_,_,_,sv⟩ := cell
  obtain ⟨d,vv,da,rv⟩ := left
  obtain ⟨c,jj,ca,ij⟩ := right
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨m,ee⟩ := add e e
  obtain ⟨n,me⟩ := add m e
  obtain ⟨x,dv⟩ := add d v
  obtain ⟨y,cj⟩ := add c j
  have xy := g.cancel (az_rotate w (an_swap w da) dv rv)
    (az_rotate w (an_swap w ca) cj ij) am_refl
  have vj := (am_cancel w (three_positive w ee me).2 (band_triple w ee me vv dv)
    (band_triple w ee me jj cj)).mpr xy
  have ri := g.cancel (an_swap w ((ag_rows w am_refl vj am_refl).mp rv)) (an_swap w ij) am_refl
  have sb := g.cancel (an_swap w ((ag_rows w am_refl vj am_refl).mp sv)) (an_swap w other) am_refl
  exact ⟨(pin (rw_exact pin (am_star_axis w (rc_self w hr))) (am_rev ri)).symm,
    (pin (rw_exact pin (am_star_axis w (rc_self w hs))) (am_rev sb)).symm⟩

/-- The signed difference x = r-v has weight 3x. -/
theorem band_weight (w : rw_marked Q e o f M D P)
    (lab : BandLabel Q r v a k) (weight : CentralWeight Q a k z) :
    ∃ x y, IntrinsicSum Q v a x ∧ IntrinsicSum Q v x r ∧
      IntrinsicSum Q x x y ∧ IntrinsicSum Q y x z := by
  obtain ⟨d,vv,da,rv⟩ := lab
  obtain ⟨b,aa,bk⟩ := weight
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,va⟩ := add v a
  obtain ⟨y,xx⟩ := add x x
  have vx := az_rotate w vv va da
  have dx := defect_assoc w vv vx (an_swap w rv)
  have db := raq_medial w va va vv aa xx
  exact ⟨x,y,va,vx,xx,defect_assoc w (an_swap w db) dx bk⟩

#print axioms BandCell
#print axioms BandLabel
#print axioms band_cell_iff
#print axioms band_flip
#print axioms band_whole
#print axioms band_label_counts
#print axioms band_label_total
#print axioms band_label_unique
#print axioms band_triple
#print axioms band_injective
#print axioms band_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
