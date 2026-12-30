import AbcReturnLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j m n r s K : X}

/-- One support reads the height directly, as the square of a sum,
    or as the square of half a sum. -/
def AbcTriRead (Q : X → X → Prop) (e o R K : X) : Prop :=
  AbcSmooth Q e o R K ∨
    ∃ u v t, AbcSmooth Q e o R u ∧ AbcSmooth Q e o R v ∧ IntrinsicSum Q u v t ∧
      (am_mul Q e o t t K ∨ ∃ z, IntrinsicSum Q z z t ∧ am_mul Q e o z z K)

/-- The two legs give b² + (a+c)² = 2z and a² + c² = z.
    Either leg's radical or the radical of K = z² suffices to read K. -/
theorem abc_tri_views (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (lift : AbcRightLift Q e o d a b c n r i j K m s) :
    ∃ A B C T, rc_count Q e o A ∧ rc_count Q e o B ∧ rc_count Q e o C ∧
      am_mul Q e o A B T ∧ am_mul Q e o T C s ∧
      (∀ R, (CountDvd Q e o A R ∨ CountDvd Q e o B R ∨ CountDvd Q e o C R) →
        AbcTriRead Q e o R K) := by
  obtain ⟨l,x,y,z,u,v,t,_,_,_,_,_,al,bl,ac,_,aa,cc,uv,legs,out,_⟩ := lift
  obtain ⟨_,_,_,xx,_,zz⟩ := legs
  obtain ⟨hK,nK,_⟩ := abc_positive w out
  obtain ⟨A,ia⟩ := abc_radical_exists w out.1 out.2.2.1
  obtain ⟨B,jb⟩ := abc_radical_exists w out.2.1 out.2.2.2.1
  obtain ⟨C,kc⟩ := abc_radical_exists w hK nK
  obtain ⟨T,AB,TC⟩ := abc_split_radical w out ia jb kc
  have smooth {h H g R : X} (rad : AbcRadical Q e o h H)
      (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
      (gh : CountDvd Q e o g h) (HR : CountDvd Q e o H R) : AbcSmooth Q e o R g := by
    refine ⟨hg,ng,?_⟩
    intro p hp pg
    exact cd_trans w ((rad.2 H rad.1).mp (cd_self w rad.1) p hp.1 hp.2.1
      ((count_image_prime w hp.1 hp.2.1).mp hp) (cd_trans w pg gh)) HR
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  have ha := point.1
  have hb := point.2.1
  have na := point.2.2.1
  have nb := point.2.2.2.1
  have sum := point.2.2.2.2.2.1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨W,dbl⟩ := plus t t
  refine ⟨A,B,C,T,ia.1,jb.1,kc.1,AB,TC,?_⟩
  intro R choice
  rcases choice with AR|BR|CR
  · have hl := count_add w ha hc al
    have nl := abc_add_live w ha hc na al
    obtain ⟨U,hU,bb⟩ := cd_mul w hb hb
    obtain ⟨V,hV,ll⟩ := cd_mul w hl hl
    obtain ⟨p,_,ab⟩ := cd_mul w ha hb
    obtain ⟨q,_,bc⟩ := cd_mul w hb hc
    obtain ⟨g,tU⟩ := plus t U
    have up := ag_distrib w sum aa ab ac
    have pU := ag_distrib w sum (aq_comm w ab (cd_axis w hb)) bb bc
    have tq := ad_right w (an_group w) sum ac bc cc
    have uq := az_rotate w up pU tU
    have tg := az_rotate w tq (an_swap w uq) (an_swap w uv)
    have UW := az_rotate w (an_swap w tU) dbl (an_swap w tg)
    obtain ⟨h,_,ah⟩ := cd_mul w ha hl
    obtain ⟨k,_,ck⟩ := cd_mul w hc hl
    have ut := ag_distrib w al aa ac ah
    have tv := ag_distrib w al (aq_comm w ac (cd_axis w hc)) cc ck
    have zW := raq_medial w ut (an_swap w tv) uv dbl (ad_right w (an_group w) al ah ck ll)
    obtain ⟨Z,twice⟩ := plus z z
    have UV := az_rotate w UW (an_swap w zW) twice
    have prod := aq_quad w bl bl bb ll xx
    exact .inr ⟨U,V,Z,smooth ia hU (aq_live w bb nb nb) ⟨V,hV,prod⟩ AR,
      smooth ia hV (aq_live w ll nl nl) ⟨U,hU,aq_comm w prod (cd_axis w hV)⟩ AR,
      UV,.inr ⟨z,twice,zz⟩⟩
  · have ht := count_mul w ha hc ac
    have hW := count_add w ht ht dbl
    obtain ⟨J,_,WW⟩ := cd_mul w hW hW
    have ux := abc_square_difference w ha hc sum al aa cc bl
    have iJ := abc_square_join w ha hc aa cc ac ux uv dbl xx WW zz
    have Jj := (an_group w).cancel iJ out.2.2.2.2.2.1 am_refl
    have Wj := am_move w WW am_refl am_refl Jj
    have tW := cd_add w (cd_self w ht) (cd_self w ht) dbl
    have aW : CountDvd Q e o a W := cd_trans w ⟨c,hc,ac⟩ tW
    have cW : CountDvd Q e o c W := cd_trans w ⟨a,ha,aq_comm w ac (cd_axis w hc)⟩ tW
    exact .inr ⟨u,v,z,smooth jb (count_mul w ha ha aa) (aq_live w aa na na)
      (abc_dvd_product w aW aW aa Wj) BR,
      smooth jb (count_mul w hc hc cc) (aq_live w cc nc nc)
        (abc_dvd_product w cW cW cc Wj) BR,uv,.inl zz⟩
  · exact .inl (smooth kc hK nK (cd_self w hK) CR)

#print axioms AbcTriRead
#print axioms abc_tri_views
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
