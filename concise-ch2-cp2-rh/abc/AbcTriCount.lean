import AbcTriPool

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

variable {B C D' H L R U V W Y : X}

/-- The third entry repeats the height, so two decompositions of
    the same height with the same label contribute only once. -/
def AbcTriCount (Q : X → X → Prop) (e o R k Y U : X) : Prop :=
  AbcAtMost Q e o U (fun K j c => SameRow Q K c ∧ Within Q e o K Y ∧ AbcTriHit Q e o R k K j)

theorem abc_tri_count (w : rw_marked Q e o f M D P)
    (kl : IntrinsicSum Q k e l) (hR : rc_count Q e o R)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o) (HH : IntrinsicSum Q H H L)
    (YH : Within Q e o Y H)
    (hs : rc_count Q e o s) (sH : Within Q e o s H)
    (ss : am_mul Q e o s s z) (zs : am_mul Q e o z s u)
    (ul : rpow_at Q e o u l v) (Hk : rpow_at Q e o H k v)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BB : am_mul Q e o B B C) (CC : IntrinsicSum Q C C D')
    (DC : IntrinsicSum Q D' C W) (WB : am_mul Q e o W B V) (Vs : am_mul Q e o V s U)
    (hU : rc_count Q e o U) (UV : Within Q e o U a)
    (each : ∀ i t, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      am_mul Q e o R i t →
      AbcSmoothCodes Q e o B (fun x => AbcSmooth Q e o t x ∧ Within Q e o x L)) :
    AbcTriCount Q e o R k Y a := by
  obtain ⟨A,cover,read⟩ := abc_tri_pool w kl hR hH HH hs sH ss zs ul Hk hB nB BB CC DC WB Vs each
  have hL := count_add w hH hH HH
  intro n T hn all sep
  refine within_trans w (abc_pigeon w (R := fun x i => ∃ K j c b y, T x K j c ∧ SameRow Q K c ∧
    rc_count Q e o K ∧ rc_count Q e o j ∧ Smaller Q e o j L ∧
    am_mul Q e o L K b ∧ IntrinsicSum Q b j y ∧ A y i) hn hU ?_ ?_) UV
  · intro x hx xn
    obtain ⟨K,j,c,tx,Kc,KY,hit⟩ := all x hx xn
    have KH := within_trans w KY YH
    obtain ⟨hK,hj,jH,_⟩ := abc_tri_fit w hit kl hR hH KH hs sH ss zs ul Hk
    obtain ⟨b,_,LK⟩ := cd_mul w hL hK
    obtain ⟨y,bj⟩ := (an_group w).reversible.toProbeSum.total b j
    obtain ⟨i,hi,iU,yi⟩ := cover y ⟨K,j,b,LK,bj,KH,hit⟩
    exact ⟨i,hi,iU,K,j,c,b,y,tx,Kc,hK,hj,abc_smooth_above w hj hL jH ⟨H,hH,nH,HH⟩,LK,bj,yi⟩
  rintro x x' i i' ⟨K,j,c,b,y,tx,Kc,hK,hj,jL,LK,bj,yi⟩
    ⟨p,q,r,d,t,tx',pr,hp,hq,qL,Lp,dq,ti⟩ ii
  obtain ⟨Kp,jq⟩ := abc_smooth_unpack w hK hj jL hp hq qL LK bj Lp dq (read y t i i' yi ti ii)
  exact sep x x' K j c p q r tx tx' Kp jq (am_trans (am_rev Kc) (am_trans Kp pr))

#print axioms AbcTriCount
#print axioms abc_tri_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
