import BJtMeet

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The exponent is determined before any depth or cutoff. -/
def BJtFactor (Q : X → X → Prop) (e o p a d : X) : Prop :=
  ((SameRow Q a o ∨ ¬ Box Q e o a e) ∧ SameRow Q d p) ∨
    (¬ SameRow Q a o ∧ Box Q e o a e ∧ am_mul Q e o p p d)

theorem bjt_join_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (fresh : ¬ CountDvd Q e o p v)
    (pp : am_mul Q e o p p d) (dv : am_mul Q e o d v z)
    (dn : CountDvd Q e o d n) (vn : CountDvd Q e o v n) : CountDvd Q e o z n := by
  obtain ⟨a,ha,da⟩ := dn
  obtain ⟨b,hb,pa⟩ := cd_mul w hp.1 ha
  have pb := bhc_assoc w pp pa da
  obtain ⟨c,hc,vc⟩ := vn
  obtain ⟨g,hg,pg⟩ := (count_euclid w hp hv hc vc ⟨b,hb,pb⟩).resolve_left fresh
  obtain ⟨t,_,vg⟩ := cd_mul w hv hg
  have tb := (am_cancel w hp.2.1 (packet_commute w vg pg vc) pb).mpr am_refl
  obtain ⟨j,hj,pj⟩ := (count_euclid w hp hv hg (am_move w vg am_refl am_refl tb)
    ⟨a,ha,pa⟩).resolve_left fresh
  exact ⟨j,hj,am_compose w (aq_comm w dv (cd_axis w hv)) (am_compose w pp pj pg) vc⟩

theorem bjt_more (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hu : rc_count Q e o u) (meet : BJtMeet Q e o F u v)
    (hp : CountPrime Q e o p) (fresh : ¬ CountDvd Q e o p u) (pa : F p a)
    (factor : BJtFactor Q e o p a d) (pu : am_mul Q e o p u m) (dv : am_mul Q e o d v z) :
    BJtMeet Q e o F m z := by
  have hd : rc_count Q e o d := by
    rcases factor with ⟨_,dp⟩|⟨_,_,pp⟩
    · exact count_move w hp.1 (am_rev dp)
    exact count_mul w hp.1 hp.1 pp
  have pd : CountDvd Q e o p d := by
    rcases factor with ⟨_,dp⟩|⟨_,_,pp⟩
    · exact cd_move w (cd_self w hp.1) am_refl (am_rev dp)
    exact ⟨p,hp.1,pp⟩
  have nd : ¬ SameRow Q d o := by
    rcases factor with ⟨_,dp⟩|⟨_,_,pp⟩
    · exact fun h => hp.2.1 (am_trans (am_rev dp) h)
    exact aq_live w pp hp.2.1 hp.2.1
  have hv := meet.1
  have vz : CountDvd Q e o v z := ⟨d,hd,aq_comm w dv (cd_axis w hv)⟩
  have dz : CountDvd Q e o d z := ⟨v,hv,dv⟩
  have um : CountDvd Q e o u m := ⟨p,hp.1,aq_comm w pu (cd_axis w hu)⟩
  refine ⟨count_mul w hd hv dv,aq_live w dv nd meet.2.1,
    ⟨bjt_join w hp hu fresh pu (cd_trans w pd dz) (cd_trans w meet.2.2.1.1 vz),?_⟩,?_⟩
  · intro q b r hq qm qb nb small qq
    rcases count_euclid w hq hp.1 hu pu qm with qp|qu
    · have same := bhc_prime w hq hp qp
      have ba := data.2.2 q p b a hq.1 hq.2.1 same qb pa
      rcases factor with ⟨ao|no,_⟩|⟨_,_,pp⟩
      · exact (nb (am_trans ba ao)).elim
      · exact (no (bo_box w ba small)).elim
      exact cd_move w dz (am_congr w pp qq (am_rev same) (am_rev same)) am_refl
    exact cd_trans w (meet.2.2.1.2 q b r hq qu qb nb small qq) vz
  intro n hn cover
  have vn := meet.2.2.2 n hn ⟨cd_trans w um cover.1,fun q b r hq qu =>
    cover.2 q b r hq (cd_trans w qu um)⟩
  have pv := bjt_fresh w hu meet hp fresh
  have pm : CountDvd Q e o p m := ⟨u,hu,pu⟩
  rcases factor with ⟨_,dp⟩|⟨na,small,pp⟩
  · exact bjt_join w hp hv pv (am_move w dv dp am_refl am_refl) (cd_trans w pm cover.1) vn
  exact bjt_join_square w hp hv pv pp dv (cover.2 p a d hp pm pa na small pp) vn

#print axioms BJtFactor
#print axioms bjt_join_square
#print axioms bjt_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
