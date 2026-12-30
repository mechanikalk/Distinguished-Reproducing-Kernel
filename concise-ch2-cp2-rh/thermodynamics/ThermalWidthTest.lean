import ThermalProfile

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Compare the loss of a trial pair of mode totals with the
    transported width at the same prefix. No total is specified. -/
def WidthMatch (Q : X → X → Prop) (e o k l n Y B R S V : X) : Prop :=
  ∃ c d r s v, am_mul Q e o k Y c ∧ am_mul Q e o l B d ∧
    am_mul Q e o R c r ∧ am_mul Q e o S d s ∧ am_mul Q e o V n v ∧ IntrinsicSum Q s v r

theorem thermal_width_match (w : rw_marked Q e o f M D P)
    (rr : Aligned Q e R) (rs : Aligned Q e S) (sv : IntrinsicSum Q S V R)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n) :
    WidthMatch Q e o k l n Y B R S V := by
  obtain ⟨r,rn,_⟩ := am_total w rr n
  obtain ⟨s,sn,_⟩ := am_total w rs n
  obtain ⟨v,vn,_⟩ := am_total w (az_diff_axis w rs rr sv) n
  exact ⟨n,n,r,s,v,ky,lb,rn,sn,vn,ad_right w (an_group w) sv sn vn rn⟩

/-- The origin relates the two totals. A second evaluation with
    nonzero transfer fixes the common value. -/
theorem thermal_two_tests (w : rw_marked Q e o f M D P)
    (rr : Aligned Q e R) (rs : Aligned Q e S)
    (sv : IntrinsicSum Q S V R) (nv : ¬ SameRow Q V o) :
    WidthMatch Q e o k l n Y B e e o ∧ WidthMatch Q e o k l n Y B R S V ↔
      am_mul Q e o k Y n ∧ am_mul Q e o l B n := by
  constructor
  · rintro ⟨⟨a,b,g,h,i,ka,lb,ea,eb,oi,hi⟩,c,d,r,s,v,kc,ld,rc,sd,vn,vs⟩
    have io := (am_zero w oi).mpr (.inl am_refl)
    have ba := am_trans (am_congr w am_one_left eb am_refl am_refl)
      (am_trans ((rc_add_zero w io).mp hi) (am_congr w ea am_one_left am_refl am_refl))
    have dc := am_trans (am_congr w ld lb am_refl am_refl)
      (am_trans ba (am_congr w ka kc am_refl am_refl))
    obtain ⟨t,vc,_⟩ := am_total w (ad_axis w vn) c
    have vt := ad_right w (an_group w) sv (am_move w sd am_refl dc am_refl) vc rc
    have cn := (am_cancel w nv vc vn).mpr ((an_group w).cancel vt vs am_refl)
    exact ⟨am_move w kc am_refl am_refl cn,am_move w ld am_refl am_refl (am_trans dc cn)⟩
  rintro ⟨ky,lb⟩
  exact ⟨thermal_width_match w am_unit am_unit ((rc_add_zero w am_refl).mpr am_refl) ky lb,
    thermal_width_match w rr rs sv ky lb⟩

/-- The two tests are actual steps of the original table. Every
    other prefix then gives the same response. -/
theorem thermal_all_tests (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (k l n : X) :
    WeightedStep Q e o K L a b o o o e e o ∧
    ∃ y q R S V, WeightedStep Q e o K L a b e y q R S V ∧ ¬ SameRow Q V o ∧
    ∀ Y B, (WidthMatch Q e o k l n Y B e e o ∧ WidthMatch Q e o k l n Y B R S V ↔
      am_mul Q e o k Y n ∧ am_mul Q e o l B n) ∧
      ((∀ x y q R S V, WeightedStep Q e o K L a b x y q R S V →
        WidthMatch Q e o k l n Y B R S V) ↔ am_mul Q e o k Y n ∧ am_mul Q e o l B n) := by
  have null := thermal_null_step w k' l' ca cb
  obtain ⟨y,q,R,S,V,live⟩ := thermal_step_exists w k' l' ca cb e
  have nv := thermal_live_step w k' l' nb (am_one_live w) live
  have extract : ∀ {x y q R S V}, WeightedStep Q e o K L a b x y q R S V →
      Aligned Q e R ∧ Aligned Q e S ∧ IntrinsicSum Q S V R := by
    rintro x' y' q' R' S' V' ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ry,_,_,_,_,_,_,_,_,_,ve,vc,vj⟩
    obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' ry
    have rc := am_closed w hh (ad_axis w hh)
    exact ⟨am_closed w ve (am_closed w hc rc),am_closed w vc rc,ag_distrib w cj vc vj ve⟩
  obtain ⟨rr,rs,sv⟩ := extract live
  refine ⟨null,y,q,R,S,V,live,nv,?_⟩
  intro Y B
  have iff := thermal_two_tests (k:=k) (l:=l) (n:=n) (Y:=Y) (B:=B) w rr rs sv nv
  refine ⟨iff,fun all => iff.mp ⟨all _ _ _ _ _ _ null,all _ _ _ _ _ _ live⟩,?_⟩
  rintro ⟨ky,lb⟩ x' y' q' R' S' V' step
  obtain ⟨rr',rs',sv'⟩ := extract step
  exact thermal_width_match w rr' rs' sv' ky lb

#print axioms WidthMatch
#print axioms thermal_width_match
#print axioms thermal_two_tests
#print axioms thermal_all_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
