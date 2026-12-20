import AbcLayout
import AbcIndices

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

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- Count one leading digit at each weight from one through l. -/
def AbcTriangle (Q : X → X → Prop) (e o l t : X) : Prop :=
  ∀ F : X → X → Prop, (∀ i, SameRow Q i o → F i o) →
    (∀ i j x y, F i x → IntrinsicSum Q i e j → IntrinsicSum Q x j y → F j y) → F l t

theorem abc_triangle_cases (tri : AbcTriangle Q e o l t) :
    (SameRow Q l o ∧ SameRow Q t o) ∨
    ∃ i x, rc_count Q e o i ∧ AbcTriangle Q e o i x ∧ IntrinsicSum Q i e l ∧
      IntrinsicSum Q x l t := by
  refine (tri (fun j y => rc_count Q e o j ∧ AbcTriangle Q e o j y ∧
    ((SameRow Q j o ∧ SameRow Q y o) ∨
      ∃ i x, rc_count Q e o i ∧ AbcTriangle Q e o i x ∧ IntrinsicSum Q i e j ∧
        IntrinsicSum Q x j y)) ?_ ?_).2.2
  · exact fun j jo => ⟨rc_null jo,fun _ start _ => start j jo,.inl ⟨jo,am_refl⟩⟩
  rintro i j x y ⟨hi,prev,_⟩ ij xj
  exact ⟨rc_succ hi ij,fun F start step => step i j x y (prev F start step) ij xj,
    .inr ⟨i,x,hi,prev,ij,xj⟩⟩

theorem abc_triangle_unique (w : rw_marked Q e o f M D P)
    (tri : AbcTriangle Q e o l t) (other : AbcTriangle Q e o i x)
    (li : SameRow Q l i) : SameRow Q t x := by
  refine (tri (fun j b => rc_count Q e o j ∧ ∀ r s, AbcTriangle Q e o r s →
    SameRow Q j r → SameRow Q b s) ?_ ?_).2 i x other li
  · intro j jo
    refine ⟨rc_null jo,?_⟩
    intro r s t' jr
    rcases abc_triangle_cases t' with ⟨_,so⟩|⟨_,_,ha,_,ar,_⟩
    · exact am_rev so
    exact (roc_live w ha ar (am_trans (am_rev jr) jo)).elim
  rintro a b c d ⟨ha,ih⟩ ab cb
  refine ⟨rc_succ ha ab,?_⟩
  intro r s t' br
  rcases abc_triangle_cases t' with ⟨ro,_⟩|⟨p,q,_,prev,pr,qr⟩
  · exact (roc_live w ha ab (am_trans br ro)).elim
  have cq := ih _ _ prev (rc_injective w ab pr br)
  exact (an_group w).single ((ag_rows w cq br am_refl).mp cb) qr

/-- The length of each factor counts its leading digit as well.
    If this weighted length is nonzero the upper power is strict. -/
def AbcTop (Q : X → X → Prop) (e o B l n u : X) : Prop :=
  ∃ T j z, AbcTriangle Q e o l T ∧ IntrinsicSum Q u T j ∧ rpow_at Q e o B j z ∧
    Within Q e o n z ∧ (¬ SameRow Q j o → Smaller Q e o n z)

theorem abc_layout_top (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (lay : AbcLayout Q e o B l n s u v) : AbcTop Q e o B l n u := by
  have plus := (an_group w).reversible.toProbeSum.total
  have nB := abc_digits_base_live w eB
  refine (lay (fun i a _ x _ => rc_count Q e o i ∧ rc_count Q e o a ∧
    AbcTop Q e o B i a x) ?_ ?_).2.2
  · intro i a _ io ae _
    exact ⟨rc_null io,count_move w (count_one w) (am_rev ae),o,o,e,fun _ start _ => start i io,
      (rc_add_zero w am_refl).mpr am_refl,rpow_zero (cd_axis w hB),
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ae⟩,fun no => (no am_refl).elim⟩
  rintro i k a b c d g p h t x y z r ⟨hi,ha,T,j,A,tri,xt,bA,aA,_⟩ ik hg ng gp pa _ dig hk xh _
  have hp := abc_power_count w hg gp
  have hA := abc_power_count w hB bA
  have nA := abc_power_live w hB nB bA
  have nk := roc_live w hi ik
  obtain ⟨_,F,G,bF,bG,_,gG⟩ := abc_digits_range w hB eB dig
  obtain ⟨L,hL⟩ := plus h e
  have bg := rpow_succ bF hL bG
  have hG := abc_power_count w hB bg
  obtain ⟨H,gh,hH,_,_⟩ := abc_power w hG (abc_power_live w hB nB bg) (rpow_count gp)
  have pH := abc_power_strict w hg ng hG (abc_power_live w hB nB bg) gG nk gp gh
  obtain ⟨D',_,ld⟩ := cd_mul w (rpow_count bg) (rpow_count gp)
  have tk := ad_right w (an_group w) hL hk am_one_left ld
  have bH := abc_power_iterate w bg gh ld
  obtain ⟨U,tu⟩ := plus T k
  obtain ⟨J,jd⟩ := plus j D'
  have zu := raq_medial w xt tk xh tu jd
  obtain ⟨Y,_,ay⟩ := cd_mul w hA hp
  obtain ⟨Z,hZ,az⟩ := cd_mul w hA hH
  have cy := abc_mul_mono w ha hp aA (abc_within_self w p) (aq_comm w pa (cd_axis w ha)) ay
  have yz := (abc_dilate w hp hH hA nA ay az).mp pH
  have hc := count_mul w hp ha pa
  have cz := (abc_order w hZ hc).resolve_left (fun zc => read_no_back w yz (within_trans w zc cy))
  obtain ⟨q,hq,nq,cq⟩ := cz
  exact ⟨rc_succ hi ik,hc,U,J,Z,fun S start step => step i k T U (tri S start step) ik tu,
    zu,rpow_add w bA bH jd az,⟨q,hq,cq⟩,fun _ => ⟨q,hq,nq,cq⟩⟩

/-- A term reaching the ith power, i positive, requires strictly
    more than i weighted digits. -/
theorem abc_top_strict (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (ni : ¬ SameRow Q i o) (bp : rpow_at Q e o B i p) (pn : Within Q e o p n)
    (top : AbcTop Q e o B l n u) (tri : AbcTriangle Q e o l t)
    (ut : IntrinsicSum Q u t j) : Smaller Q e o i j := by
  obtain ⟨T,J,z,other,uT,bz,nz,strict⟩ := top
  have jJ := (an_group w).single ((ag_rows w am_refl (abc_triangle_unique w tri other am_refl)
    am_refl).mp ut) uT
  have bj := rpow_move w bz am_refl (am_rev jJ) am_refl
  have ij := (abc_index_order w hB eB bp bj).mpr (within_trans w pn nz)
  have nJ : ¬ SameRow Q J o := by
    intro Jo
    have ji : Within Q e o j i :=
      ⟨i,rpow_count bp,an_swap w ((rc_add_zero w (am_trans jJ Jo)).mpr am_refl)⟩
    exact ni (am_trans (count_bound_antisymm w ij ji) (am_trans jJ Jo))
  exact (abc_index_strict w hB eB bp bj).mpr
    ((abc_order w (abc_power_count w hB bz) (abc_power_count w hB bp)).resolve_left
      (fun zp => read_no_back w (strict nJ) (within_trans w zp pn)))

#print axioms AbcTriangle
#print axioms abc_triangle_cases
#print axioms abc_triangle_unique
#print axioms AbcTop
#print axioms abc_layout_top
#print axioms abc_top_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
