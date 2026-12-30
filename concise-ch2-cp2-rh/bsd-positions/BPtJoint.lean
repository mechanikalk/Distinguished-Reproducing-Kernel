import BPtTest
import BPtRoom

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

/-- In the test, the candidate must descend from u, keep the same
    earlier marks, and pass every odd-clearing comparison. -/
def BPtCheck (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G H : X → X → Prop) (u : X) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ x y z c p a n d v r t s,
      rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c →
      BUSpan Q e o A B C u x → ¬ C x → ¬ BUSpan Q e o A B C x u →
      IntrinsicSum Q y z o → BPtSeen Q e o A B h j F G x y →
      BPtMark Q e o A B h F G x y z c p a n d d → BKAt Q e o H n p v →
      am_mul Q e o d v r → am_mul Q e o k r t → am_mul Q e o n n s → Box Q e o t s

/-- Once such descents exist, testing just these marked positions
    decides fading on any specified layer of the same coefficient. -/
theorem bpt_joint (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (test : BORepeat Q e o (BUCoeff Q e o A B h) l H)
    (room : BPtRoom Q e o A B h j C F G u) :
    BOFades Q e o (BUCoeff Q e o A B h) l ↔ BPtCheck Q e o A B h j C F G H u := by
  have src := (bu_reading w hA hB mask).1
  have data := (bo_layer w src test).2
  have small := bcv_first w hA hB mask nh test
  have eq : BOFades Q e o (BUCoeff Q e o A B h) l ↔ BOThin Q e o H :=
    bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) test am_refl
  refine eq.trans ⟨?_,?_⟩
  · intro thin k hk nk
    obtain ⟨b,hb,late⟩ := bpt_all w data small thin hk nk
    refine ⟨b,hb,?_⟩
    intro x y z c p a n d v r t s hc nc bc _ _ _ _ _ mark
    exact late A B h F G c p a n d v r t s hc nc bc mark.1
  intro check
  apply bpt_one (A:=A) (B:=B) (h:=h) (F:=F) (G:=G) w data small prime.1 prime.2.1
  intro k hk nk
  obtain ⟨m,hm,late⟩ := check k hk nk
  obtain ⟨b,hb,access⟩ := room
  obtain ⟨g,hg,both⟩ := bb_middle_after w hm hb
  refine ⟨g,hg,?_⟩
  intro c hc nc gc
  obtain ⟨mc,bc,_⟩ := both c gc
  obtain ⟨x,y,z,ux,miss,xu,yz,seen,each⟩ := access c o hc (rc_null am_refl)
  obtain ⟨p,a,n,d,r,_,mark,jd,pr⟩ := each c hc nc bc (bo_inside w)
  have gap := mark.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,left,_⟩ := id gap
  obtain ⟨hp,_,hn,_⟩ := left
  obtain ⟨v,obs⟩ := (bk_at_data w data hn).1 p hp.1 hp.2.1
  obtain ⟨t,dv,_⟩ := am_total w (cd_axis w gap.1) v
  obtain ⟨q,kt,_⟩ := am_total w (cd_axis w hk) t
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  exact ⟨p,a,n,d,r,v,t,q,s,gap,jd,pr,obs,dv,kt,nn,
    late x y z c p a n d v t q s hc nc mc ux miss xu yz seen mark obs dv kt nn⟩

#print axioms BPtCheck
#print axioms bpt_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
