import BZaLast
import BZaMeet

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- The endpoint fixes the prime, independently of the equation, lists
    and precision. Use that prime for both the hit and the signed total. -/
def BZaEdge (Q : X → X → Prop) (e o A B h k : X) (F G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      (∃ p, BZaLast Q e o n p) ∧ ∀ p, BZaLast Q e o n p →
        ¬ CountDvd Q e o p h ∧ BYyHit Q e o A B p k F G ∧
        ∃ u, BMvRead Q e o A B p k F G n u ∧ BEBox Q e o m e n u

theorem bza_edge (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R)
    (sum : IntrinsicSum Q i j k) :
    BZaEdge Q e o A B h k (fun x y => F x y ∨ R x y) G ↔
      BYyFit Q e o A B h k (fun x y => F x y ∨ R x y) G ∧
      BOFades Q e o (BUCoeff Q e o A B h) k := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨hk,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  constructor
  · intro edge
    constructor
    · obtain ⟨b,hb,late⟩ := edge e (count_one w) (am_one_live w)
      obtain ⟨n,bn⟩ := plus b e
      obtain ⟨⟨p,last⟩,all⟩ := late n (rc_succ hb bn) (roc_live w hb bn) ⟨e,count_one w,bn⟩
      obtain ⟨keep,hit,_⟩ := all p last
      exact ⟨p,last.1,keep,hit⟩
    apply (bza_tests w hA hB mask nh path).1.mpr
    intro m hm nm t ht nt
    obtain ⟨l,hl,avoid⟩ := bza_eventually w ht nt
    obtain ⟨b,hb,late⟩ := edge m hm nm
    obtain ⟨c,lb⟩ := plus l b
    refine ⟨c,count_add w hl hb lb,?_⟩
    intro n hn nn cn
    obtain ⟨_,skip⟩ := avoid n hn (within_trans w ⟨b,hb,lb⟩ cn)
    obtain ⟨⟨p,last⟩,all⟩ := late n hn nn (within_trans w ⟨l,hl,an_swap w lb⟩ cn)
    have hp := last.1
    obtain ⟨keep,hit,a,marked,x,d,y,ma,sq,ed,box⟩ := all p last
    obtain ⟨g,hg,ph⟩ := cd_mul w hp.1 hh
    obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hk
    obtain ⟨_,_,_,_,_,_,_,_,force⟩ := byy_test w hA hB mask nh path hp keep ph right first second sum
    have out := (bo_layer w (bu_data w (bu_law w hA hB hg)) right).2
    obtain ⟨v,total⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
    have av := (force hit).1 n a v hn nn marked total
    refine ⟨p,g,H,v,hp,skip p last,?_,ph,right,total,x,d,y,am_move w ma am_refl av am_refl,sq,ed,box⟩
    intro z pc
    obtain ⟨r,hr,pr⟩ := last.2.1
    exact ⟨r,hr,(ag_rows w (am_congr w (am_one_right w (cd_axis w hp.1)) pc am_refl am_refl)
      am_refl am_refl).mp pr⟩
  rintro ⟨fit,fade⟩
  have apart := (byy_match w hA hB mask nh path first second sum).mp fit
  obtain ⟨q,J,_,_,test,t,ht,nt,valid⟩ := byy_spectrum w hA hB mask nh first second sum
  have qo := test.mpr apart
  obtain ⟨l,hl,late⟩ := bza_eventually w ht nt
  intro m hm nm
  obtain ⟨b,hb,small⟩ := (bza_tests w hA hB mask nh path).2.mp fade m hm nm
  obtain ⟨c,lb⟩ := plus l b
  refine ⟨c,count_add w hl hb lb,?_⟩
  intro n hn nn cn
  obtain ⟨has,skip⟩ := late n hn (within_trans w ⟨b,hb,lb⟩ cn)
  refine ⟨has,?_⟩
  intro p last
  have hp := last.1
  obtain ⟨keep,view⟩ := valid p hp (skip p last)
  obtain ⟨g,_,ph⟩ := cd_mul w hp.1 hh
  obtain ⟨H,right⟩ := bo_supply (F:=BUCoeff Q e o A B g) hk
  obtain ⟨_,_,_,copies,_,_,hit⟩ := view G g H path ph right
  obtain ⟨y,atp⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨a,v,marked,total,va⟩ := (copies n o hn nn).mpr
    ⟨y,atp,am_move w am_zero_left (am_rev qo) am_refl am_refl⟩
  obtain ⟨x,d,z,mv,sq,ed,box⟩ := small n hn nn (within_trans w ⟨l,hl,an_swap w lb⟩ cn)
    p g H v hp keep ph right total
  exact ⟨keep,hit.mpr qo,a,marked,x,d,z,
    am_move w mv am_refl ((rc_add_zero w am_refl).mp va) am_refl,sq,ed,box⟩

theorem bza_locked (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j) (sum : IntrinsicSum Q i j k) :
    (BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) k) ↔
      ∃ C D F R, BVPick Q e o A B i C F ∧ BVPick Q e o A B j D R ∧
        ∀ T U I J, BYySub Q e o A B i C F T I → BYySub Q e o A B j D R U J →
          BZaEdge Q e o A B h k (fun x y => I x y ∨ J x y) G := by
  have rank := byy_rank w hA hB mask nh path hi hj sum
  constructor
  · rintro ⟨ind,fade⟩
    obtain ⟨C,D,F,R,first,second,test⟩ := rank.mp ind
    refine ⟨C,D,F,R,first,second,?_⟩
    intro T U I J left right
    exact (bza_edge w hA hB mask nh path (bsg_marks w left.1) (bsg_marks w right.1) sum).mpr
      ⟨test T U I J left right,fade⟩
  rintro ⟨C,D,F,R,first,second,test⟩
  refine ⟨rank.mpr ⟨C,D,F,R,first,second,?_⟩,?_⟩
  · intro T U I J left right
    exact ((bza_edge w hA hB mask nh path (bsg_marks w left.1) (bsg_marks w right.1) sum).mp
      (test T U I J left right)).1
  have base := test C D F R ⟨first,fun _ h => h,e,e,fun _ _ h => .inl h⟩
    ⟨second,fun _ h => h,e,e,fun _ _ h => .inl h⟩
  exact ((bza_edge w hA hB mask nh path (bsg_marks w first) (bsg_marks w second) sum).mp base).2

#print axioms BZaEdge
#print axioms bza_edge
#print axioms bza_locked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
