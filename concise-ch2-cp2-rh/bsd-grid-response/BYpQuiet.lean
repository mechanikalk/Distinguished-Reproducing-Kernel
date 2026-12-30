import BYpRead
import BSlStride
import BKTransfer
import BHwWide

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

/-- Fix p first, then take one tail for every insertion on that grid. -/
def BYpQuiet (Q : X → X → Prop) (e o A B p i : X) (F G : X → X → Prop) : Prop :=
  ∃ b, rc_count Q e o b ∧ ∀ a N v k, rc_count Q e o a → ¬ SameRow Q a o →
    Within Q e o b a → BYpRead Q e o A B p i F G a N v k →
    ∀ x y, ¬ BYpHit Q e o A B p i F G N v k x y

/-- The bound is on the original total. There is no insertion-dependent
    multiplier, slack, extra exclusion or separately fitted coefficient. -/
theorem byp_quiet (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (scan : CountRead Q e o (BVLeft Q e o A B p F) m c s)
    (cell : BVCell Q e o p x y t) (seen : BQSeen Q e o (BVLeft Q e o A B p F) m t) :
    BYpQuiet Q e o A B p i F G ↔ BEAfter Q e o G p e := by
  constructor
  · rintro ⟨b,hb,none⟩
    refine ⟨b,hb,?_⟩
    intro a u ha na ba orig
    obtain ⟨k,hk,aa⟩ := cd_mul w ha ha
    obtain ⟨N,v,δ,read,_,pu,test⟩ := byp_read w data hi hp pp scan cell seen ha na aa orig
    have hu := bo_signed w (bo_sum_data w data) orig
    have box := (bhw_box w (whole_mul w (.inl hp.1) hu pu) hk).resolve_right
      (fun big => none a N v k ha na ba read x y (test big))
    exact ⟨δ,k,k,pu,aa,am_one_left,box⟩
  rintro ⟨b,hb,all⟩
  refine ⟨b,hb,?_⟩
  intro a N v k ha na ba read x y hit
  obtain ⟨u,orig⟩ := (bo_sum_data w (bo_sum_data w data)).1 a ha na
  obtain ⟨δ,atp⟩ := (bk_at_data w data read.1).1 p hp.1 hp.2.1
  obtain ⟨r,l,hr,re,pa,lr⟩ := read.2.2.2.1
  have aa := read.2.2.2.2.1
  have pu := bsl_endpoint w data hp.1 hp.2.1 ha hr re pa lr orig atp
  exact byp_effect w hA hB data hi hp read (count_mul w ha ha aa) atp hit
    (be_read w (all a u ha na ba orig) pu aa am_one_left)

theorem byp_fades (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B j C F)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BOFades Q e o (BUCoeff Q e o A B h) i ↔
      BVOutside Q e o (fun p => BYpQuiet Q e o A B p i F G) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have room := byp_room w hA hB mask nh pick
  have same := bo_replace w src src (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl) path am_refl
  refine same.trans ((be_after w).trans ?_)
  constructor
  · intro thin
    refine bv_map room ?_
    rintro p hp ⟨m,c,s,t,x,y,pp,scan,cell,seen⟩
    exact (byp_quiet w hA hB data hi hp pp scan cell seen).mpr (thin p hp.1 hp.2.1)
  intro quiet k hk _
  obtain ⟨p,_,hp,_,⟨d,hd,_,kd⟩,⟨m,c,s,t,x,y,pp,scan,cell,seen⟩,tail⟩ :=
    bv_witness w (bv_join w (bce_after w hk) (bv_join w room quiet))
  obtain ⟨b,hb,all⟩ := (byp_quiet w hA hB data hi hp pp scan cell seen).mp tail
  exact ⟨b,hb,fun a u ha na ba orig =>
    byo_less w hk hp.1 hp.2.1 (count_one w) ha (bo_signed w (bo_sum_data w data) orig)
      ⟨d,hd,kd⟩ (all a u ha na ba orig)⟩

#print axioms BYpQuiet
#print axioms byp_quiet
#print axioms byp_fades
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
