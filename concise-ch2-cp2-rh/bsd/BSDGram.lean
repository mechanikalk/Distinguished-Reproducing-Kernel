import HVFound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a h n p q r x y u v : X}
variable {K L : X → X → X → Prop}
variable {U V Y Z N : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}

/-- Proportional readings against every valid test, including tests
    outside the observed space. This comparison uses no coordinates. -/
def BSDScale (Q : X → X → Prop) (e o : X)
    (U Y : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))) (a : X) : Prop :=
  ∀ W, HTValid Q e W → HMRead Q e o (HOSum Q o) a U Y W

/-- At one signed value the response alone decides proportionality. -/
theorem bsd_scale (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (left : HORep Q e o r U x y) (one : HOEigen Q e o K L p h U V)
    (right : HORep Q e o r Y u v) (two : HOEigen Q e o K L p h Y Z) :
    BSDScale Q e o U Y a ↔ am_mul Q e o a y v := by
  constructor
  · intro test
    obtain ⟨m,uu,_⟩ := one.2.1
    obtain ⟨b,yu⟩ := ht_pair_total w (ho_idx w) (ho_valid two.1.1) (ho_valid one.1.1)
    have ra := ad_axis w (test U (ho_valid one.1.1) m b uu yu)
    exact (ho_scaled w k' l' pr pn en left right ra (fun W sw => test W (ho_valid sw))).2
  intro ay
  have hx := ((ho_eigen w k' l' pr pn en left).mp one).2.2.1
  have hu := ((ho_eigen w k' l' pr pn en right).mp two).2.2.1
  exact fun _ valid _ _ => ho_scale w left right (packet_commute w hx ay hu) ay valid

/-- A test proportional to a determined test preserves the same
    comparisons. The reversed pairing uses the conjugate multiplier. -/
theorem bsd_keep (w : rw_marked Q e o f M D P)
    (core : HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N U)
    (seen : HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) Y)
    (ra : Aligned Q e a) (scale : BSDScale Q e o U Y a) :
    HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N Y := by
  have idx := ho_idx w
  obtain ⟨c,rc,star,_⟩ := am_star_total w ra
  have flip : ∀ W, HTValid Q e W → ∀ s t,
      HTPair Q e o (HOSum Q o) W U s → HTPair Q e o (HOSum Q o) W Y t →
        am_mul Q e o c s t := by
    intro W valid s t wu wy
    obtain ⟨_,uw⟩ := ht_pair_total w idx (ho_valid core.1) valid
    obtain ⟨_,yw⟩ := ht_pair_total w idx (ho_valid seen) valid
    obtain ⟨_,cs,_⟩ := am_total w rc s
    have corr := ac_star_product w star (ht_pair_star w idx uw wu) (scale W valid _ _ uw yw) cs
    exact am_move w cs am_refl am_refl (am_star_congr w corr (ht_pair_star w idx yw wy) am_refl)
  refine ⟨seen,?_⟩
  intro b B C sb sc tests s t by' cy
  obtain ⟨_,bu⟩ := ht_pair_total w idx (ho_valid sb) (ho_valid core.1)
  obtain ⟨_,cu⟩ := ht_pair_total w idx (ho_valid sc) (ho_valid core.1)
  exact packet_commute w (flip B (ho_valid sb) _ _ bu by')
    (core.2 b B C sb sc tests _ _ bu cu) (flip C (ho_valid sc) _ _ cu cy)

/-- The independent midpoint criterion selects exactly the scalar
    responses. Simplicity in that family is used only in the forward direction. -/
theorem bsd_midpoint (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (seed : HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) N)
    (rep : HORep Q e o r U h e)
    (base : HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
      (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h U V)
    (other : HORep Q e o r Y x y) (ev : HOEigen Q e o K L p h Y Z) :
    HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
      (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h Y Z ↔ Aligned Q e y := by
  have idx := ho_idx w
  constructor
  · intro kept
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ac,same,_⟩ := hm_simple w idx seed base kept
    obtain ⟨_,_,atU,_⟩ := rep.2
    obtain ⟨_,_,atY,_⟩ := other.2
    have ra := ad_axis w ac
    have eq := same.2 (fun a _ => a) (.inl (.inr rfl)) _ _ atY.1
      (am_compose w ac atU.1 (am_one_right w ra))
    exact hk_aligned w ra (am_rev eq)
  intro ry
  have unit : HOEigen Q e o K L p h U V := hm_full w idx base
  have scale := (bsd_scale w k' l' pr pn en rep unit other ev).mpr (am_one_right w ry)
  have core := bsd_keep w base.1.1 ev.1.1 ry scale
  have total := fun W => ho_exists (U:=W) w k' l' pr pn en
  exact hm_narrow (hm_invariant w idx total seed) core (hm_stable w idx total seed core ev.1) ev

/-- The unit-response state, its Gram value and the locus it spans.
    The last witness tests what would change without midpoint determination. -/
def BSDGram (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (p r q h : X) : Prop :=
  ∃ U V m, HORep Q e o r U h e ∧ HOEigen Q e o K L p h U V ∧
    HTPair Q e o (HOSum Q o) U U m ∧ IntrinsicSum Q q q m ∧ ¬ SameRow Q m o ∧
    (∀ y, ¬ SameRow Q y o → ∃ x Y Z, HORep Q e o r Y x y ∧ HOEigen Q e o K L p h Y Z) ∧
    (∀ Y Z, HOEigen Q e o K L p h Y Z → ∃ x y, HORep Q e o r Y x y ∧
      ¬ SameRow Q y o ∧ am_mul Q e o h y x ∧
      ((∃ a, BSDScale Q e o U Y a) ↔ Aligned Q e y) ∧
      ∀ a, BSDScale Q e o U Y a → SameRow Q a y ∧ ¬ SameRow Q a o) ∧
    (∀ B C Y Z x y u v, HORep Q e o r B x y → HOEigen Q e o K L p h B C →
      HORep Q e o r Y u v → HOEigen Q e o K L p h Y Z →
      (∀ a, BSDScale Q e o B Y a ↔ am_mul Q e o a y v) ∧
      (BSDScale Q e o B Y e ↔ SameRow Q y v)) ∧
    (∃ N, HMProbe Q e o HOPlaces (HOSum Q o) (HOEdge Q e o K L p) (fun _ b => b) N ∧
      HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
        (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h U V ∧
      ∀ Y Z x y, HORep Q e o r Y x y → HOEigen Q e o K L p h Y Z →
        (HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
          (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h Y Z ↔ Aligned Q e y)) ∧
    ∃ Y Z x y, HORep Q e o r Y x y ∧ HOEigen Q e o K L p h Y Z ∧
      ¬ Aligned Q e y ∧ ¬ ∃ a, BSDScale Q e o U Y a

theorem bsd_gram (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (hh : am_mul Q e o h h q) : BSDGram Q e o K L p r q h := by
  have idx := ho_idx w
  have rh := ad_axis w hh
  obtain ⟨U,rep⟩ := ho_present w k' l' pr h e
  obtain ⟨V,_,act,_⟩ := ho_total w k' l' pr pn en rep
  have ev := (ho_eigen w k' l' pr pn en rep).mpr
    ⟨act,am_one_live w,am_one_right w rh,hh⟩
  have star := ht_real w idx ((ho_full w k' l' pr pn en).mp ev).2
  obtain ⟨m,uu,live⟩ := ev.2.1
  obtain ⟨_,_,_,ha,eb,qb,add⟩ := ho_metric w pr pn en rep rep uu
  have aq := ap_unique w ha (aq_second w (ap_scalar w rh) star (am_one_right w rh) hh)
  have cq := am_congr w qb (am_one_right w (ad_axis w qb)) am_refl
    (ap_unique w eb (ap_scalar w am_unit))
  have emit : ∀ y, ¬ SameRow Q y o → ∃ x Y Z, HORep Q e o r Y x y ∧ HOEigen Q e o K L p h Y Z := by
    intro y ny
    obtain ⟨x,hy,_⟩ := am_total w rh y
    obtain ⟨Y,other⟩ := ho_present w k' l' pr x y
    obtain ⟨Z,_,step,_⟩ := ho_total w k' l' pr pn en other
    exact ⟨x,Y,Z,other,(ho_eigen w k' l' pr pn en other).mpr ⟨step,ny,hy,hh⟩⟩
  refine ⟨U,V,m,rep,ev,uu,(ag_rows w aq cq am_refl).mp add,live,emit,?_,?_,?_,?_⟩
  · intro Y Z hit
    obtain ⟨x,y,other⟩ := (ho_space w k' l' pr).mp hit.1.1
    obtain ⟨_,ny,hy,_⟩ := (ho_eigen w k' l' pr pn en other).mp hit
    have iff' := fun a => bsd_scale (a:=a) w k' l' pr pn en rep ev other hit
    refine ⟨x,y,other,ny,hy,⟨?_,fun ry => ⟨y,(iff' y).mpr (am_one_right w ry)⟩⟩,?_⟩
    · rintro ⟨a,test⟩
      exact am_closed w ((iff' a).mp test) am_unit
    intro a test
    have ae := (iff' a).mp test
    exact ⟨am_congr w (am_one_right w (ad_axis w ae)) ae am_refl am_refl,
      fun ao => ny ((am_zero w ae).mpr (.inl ao))⟩
  · intro B C Y Z x y u v left one right two
    have iff' := fun a => bsd_scale (a:=a) w k' l' pr pn en left one right two
    exact ⟨iff',(iff' e).trans ⟨fun ey => am_congr w am_one_left ey am_refl am_refl,
      fun yv => am_move w am_one_left am_refl am_refl yv⟩⟩
  · obtain ⟨N,O,unit,next,seed,step,_⟩ := hm_edge_seed w k' l' pr pn en
    have total := fun W => ho_exists (U:=W) w k' l' pr pn en
    have start := hm_seed_core seed.1
    have second := hm_stable w idx total seed.1 start step
    have core : HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N U := by
      apply hm_join_reads (a:=h) w idx start second act.1
      intro B seen x y z bn bo bu
      obtain ⟨_,_,state⟩ := (ho_space w k' l' pr).mp seen
      exact hm_edge_read w pr pn en unit next rep state star bn bo bu
    have base := hm_narrow (hm_invariant w idx total seed.1) core
      (hm_stable w idx total seed.1 core act) ev
    exact ⟨N,seed,base,fun _ _ _ _ => bsd_midpoint w k' l' pr pn en seed.1 rep base⟩
  obtain ⟨y,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  have ny : ¬ SameRow Q y o := fun yo => fr.1 ((ah_anisotropic w fr.2.2.1).mpr yo)
  have off : ¬ Aligned Q e y :=
    fun ry => ny (ap_unique w (ap_scalar w ry) (ap_swap w fr.2.2.2 am_star_zero))
  obtain ⟨x,Y,Z,other,hit⟩ := emit y ny
  refine ⟨Y,Z,x,y,other,hit,off,?_⟩
  rintro ⟨_,test⟩
  exact off (am_closed w ((bsd_scale w k' l' pr pn en rep ev other hit).mp test) am_unit)

#print axioms BSDScale
#print axioms bsd_scale
#print axioms bsd_keep
#print axioms bsd_midpoint
#print axioms BSDGram
#print axioms bsd_gram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
