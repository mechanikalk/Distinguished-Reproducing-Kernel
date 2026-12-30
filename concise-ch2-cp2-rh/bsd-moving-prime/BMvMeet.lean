import BMvRead
import BMvTest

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

/-- One prime up to the square root of the endpoint bears every
    insertion and gives a small signed reading on the same run.
    It may depend on the endpoint and the requested precision. -/
def BMvMeet (Q : X → X → Prop) (e o A B h i t : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ p C F G x q, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
        am_mul Q e o p p q ∧ Within Q e o q n ∧ BPySteps Q e o A B h p i C F G ∧
        BMvRead Q e o A B p i F G n x ∧ BEBox Q e o k e n x

/-- The same mark and growth test has precisely the force of the
    conjunction. The square cut allows us to request any lower
    bound on n/p without fixing p in advance. -/
theorem bmv_meet (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hi : rc_count Q e o i) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BMvMeet Q e o A B h i t ↔
    BUIndependent Q e o A B i ∧ BOFades Q e o (BUCoeff Q e o A B h) i := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro joint
    obtain ⟨a,ha,late⟩ := joint e (count_one w) (am_one_live w)
    obtain ⟨v,av⟩ := plus a e
    obtain ⟨_,C,_,_,_,_,_,_,_,_,chain,_⟩ :=
      late v (rc_succ ha av) (roc_live w ha av) ⟨e,count_one w,av⟩
    refine ⟨⟨C,(bv_forget w (bpy_chain w hA hB mask nh chain).1).1⟩,
      (bmv_equiv w hA hB mask nh hi hd de gap ht nt).1.mpr ?_⟩
    intro k hk nk b hb
    obtain ⟨r,hr,hit⟩ := joint k hk nk
    obtain ⟨j,hj,bb⟩ := cd_mul w hb hb
    obtain ⟨m,rj⟩ := plus r j
    refine ⟨m,count_add w hr hj rj,?_⟩
    intro n hn nn mn
    obtain ⟨p,I,F,G,x,q,hp,pt,pp,qn,steps,read,small⟩ :=
      hit n hn nn (within_trans w ⟨j,hj,rj⟩ mn)
    obtain ⟨g,_,ph⟩ := cd_mul w hp.1 hh
    obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hi
    refine ⟨p,g,H,x,hp,pt,?_,ph,right,
      (bmv_read w hA hB mask nh hp (gap p hp pt).1 steps ph right hn nn).mp read,small⟩
    intro c pb
    obtain ⟨d₁,h₁,hpb|hbp⟩ := rc_distance w hp.1 hb
    · exact within_trans w (be_mono w hb ⟨d₁,h₁,hpb⟩ (aq_comm w pb (cd_axis w hb)) bb)
        (within_trans w ⟨r,hr,an_swap w rj⟩ mn)
    exact within_trans w (be_mono w hp.1 ⟨d₁,h₁,hbp⟩ pb pp) qn
  rintro ⟨⟨C,chain⟩,fades⟩ k hk nk
  obtain ⟨F,pick⟩ := bv_pick chain
  obtain ⟨G,_,late⟩ := bpy_steps w hA hB mask nh pick
  obtain ⟨p,_,hp,_,pt,steps⟩ := bv_witness w (bv_join w (bv_keep ht nt) late)
  have keep := (gap p hp pt).1
  obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
  obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hi
  have out := (bo_layer w (bu_data w (bu_law w hA hB hg)) right).2
  obtain ⟨b,hb,small⟩ := bmv_all w hA hB mask fades k hk nk
  obtain ⟨q,hq,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨r,hr,pb⟩ := cd_mul w hp.1 hb
  obtain ⟨m,qr⟩ := plus q r
  refine ⟨m,count_add w hq hr qr,?_⟩
  intro n hn nn mn
  obtain ⟨x,obs⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  refine ⟨p,C,F,G,x,q,hp,pt,pp,within_trans w ⟨r,hr,qr⟩ mn,steps,
    (bmv_read w hA hB mask nh hp keep steps ph right hn nn).mpr obs,
    small p g H n x hp keep ph right hn nn ?_ obs⟩
  intro c pc
  exact within_trans w ⟨q,hq,(ag_rows w (am_congr w pb pc am_refl am_refl)
    am_refl am_refl).mp (an_swap w qr)⟩ mn

#print axioms BMvMeet
#print axioms bmv_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
