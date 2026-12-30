import BPtFixed
import BPtScale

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

/-- Inside a single strict descent, retain one rational pair over
    an entire interval. Its measured gap at each requested ordinate
    covers at least half the prime. The same earlier marks and the
    same layer serve for the interval and the fixed-point test. -/
def BPtRoom (Q : X → X → Prop) (e o A B h j : X) (C : X → Prop)
    (F G : X → X → Prop) (u : X) : Prop :=
  ∃ b, rc_count Q e o b ∧ ∀ l t, rc_count Q e o l → rc_count Q e o t →
    ∃ x y z, BUSpan Q e o A B C u x ∧ ¬ C x ∧ ¬ BUSpan Q e o A B C x u ∧
      IntrinsicSum Q y z o ∧ BPtSeen Q e o A B h j F G x y ∧
      ∀ c, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c l →
        ∃ p a n d r, ¬ Within Q e o p t ∧
          BPtMark Q e o A B h F G x y z c p a n d d ∧
          am_mul Q e o j d r ∧ Within Q e o p r

theorem bpt_room (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (pick : BVPick Q e o A B i C F)
    (live : BULive Q e o A B u) (free : BUFree Q e o A B C u) :
    BPtRoom Q e o A B h j C F G u := by
  obtain ⟨chain,list,sub⟩ := bv_forget w pick
  have old := (bu_closed w chain).2
  obtain ⟨b,hb,supply⟩ := bsim_supply w hA hB mask nh path list old live free
  refine ⟨b,hb,?_⟩
  intro l t hl ht
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,ll⟩ := plus l l
  have hm := count_add w hl hl ll
  obtain ⟨k,mm⟩ := plus m m
  obtain ⟨r,hr,both⟩ := bb_middle_after w (count_add w hm hm mm) ht
  obtain ⟨g,hg,high⟩ := bb_middle_after w hr prime.1
  obtain ⟨rg,jg,_⟩ := high g (bo_inside w)
  obtain ⟨kg,tg,_⟩ := both g rg
  obtain ⟨_,x,y,z,_,ux,fx,xu,poles,_,_,pt,_,yz,_,_,_,_,_,each⟩ := supply b l g (bo_inside w) hl hg
  have fresh : BVFresh Q F x := fun a v hit xa =>
    fx.1 (old.2.1 a x (sub a v hit) (am_rev xa))
  have seen := bpt_fixed w two prime hA hB mask nh path list pt fresh (poles j prime jg)
  refine ⟨x,y,z,ux,fx.1,xu,yz,seen,?_⟩
  intro c hc nc bc cl
  obtain ⟨_,_,_,_,⟨p,hp,pm⟩,cols⟩ := each c hc nc bc cl
  obtain ⟨pg,_,_,a,v,n,s,t',_,lv,cv,nt,_,cell,_,_,left,right⟩ := (cols p hp).2 pm
  have lt := (bds_bound w (.inl right.2.2.2.1.1) hc).resolve_right
    (fun vc => read_no_back w lv (within_trans w vc cl))
  obtain ⟨d,gap⟩ := bpt_pair w cv lt left right
  obtain ⟨j',_,jd⟩ := cd_mul w prime.1 gap.1
  obtain ⟨q,cc⟩ := plus c c
  obtain ⟨v',qq⟩ := plus q q
  have qm := bds_harmonic_add w cl cl cc ll
  have vg := within_trans w (bds_harmonic_add w qm qm qq mm) kg
  obtain ⟨f',hf,_,vf⟩ := (bds_bound w (.inl hp.1)
    (count_add w (count_add w hc hc cc) (count_add w hc hc cc) qq)).resolve_right
      (fun pv => pg (within_trans w pv vg))
  exact ⟨p,a,n,d,j',fun p' => pg (within_trans w p' tg),⟨gap,t',nt,.inl ⟨cell,am_refl⟩⟩,
    jd,bpt_wide w gap cc qq ⟨f',hf,vf⟩ two jd⟩

#print axioms BPtRoom
#print axioms bpt_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
