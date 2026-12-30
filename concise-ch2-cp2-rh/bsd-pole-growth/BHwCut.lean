import BHwLoss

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
variable {E₀ : X → Prop}

/-- Use the original grid equation a + x = p + i with just the remaining
    affine hits. At every other index retain the existing value. -/
def BHwCut (Q : X → X → Prop) (e o A B h d i : X) (G : X → X → Prop)
    (p z : X) : Prop :=
  (BPgPrime Q e o h p ∧ ∃ r, BHwMax Q e o A B p r ∧
    ∃ a s t, BARead Q e o A B p (BCeGate Q e o d r) a s ∧
      IntrinsicSum Q p i t ∧ IntrinsicSum Q a z t) ∨
  (¬ (BPgPrime Q e o h p ∧ ∃ r, rc_count Q e o r ∧ BHwFits Q e o A B p r) ∧
    ∃ x, G p x ∧ SameRow Q x z)

/-- Read the effect of the cut from the actual jump of the original total.
    Neither a new grid coefficient nor its sign is supplied. -/
theorem bhw_cut (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (px : G p x)
    (loss : BHwLoss Q e o A B h d p l) :
    BHwCut Q e o A B h d i G p z ↔ IntrinsicSum Q x l z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have fit : ∀ r y, BPgPrime Q e o h p → BHwMax Q e o A B p r →
      BCeTotal Q e o A B h d r y →
      ∃ a s t, BARead Q e o A B p (BCeGate Q e o d r) a s ∧
        IntrinsicSum Q p i t ∧ ∀ v, IntrinsicSum Q x y v → IntrinsicSum Q a v t := by
    rintro r y ⟨pp,ph⟩ top common
    obtain ⟨a,s,b,u,t,read,jump,ab,pi,uy⟩ :=
      ((common.2 p pp ph top.2.1.2.2).2 i G path y).mpr am_refl
    have xb := (bgd_jump w data pp px).mp jump
    exact ⟨a,s,t,read,pi,fun _ xy => az_rotate w
      ((ag_rows w am_refl xb am_refl).mpr ab) xy uy⟩
  constructor
  · rintro (⟨keep,r,top,a,s,t,read,pi,az⟩ | ⟨no,b,pb,bz⟩)
    · obtain ⟨y,common⟩ := bce_common w top.1 top.2.1.1 top.2.1.2.1 mask nh prime
      have ly := (bhw_data w hA hB mask nh prime).2.2 p p l y hp np am_refl loss
        (.inl ⟨keep,r,top,common⟩)
      obtain ⟨b,_,u,other,pu,all⟩ := fit r y keep top common
      obtain ⟨v,xy⟩ := (an_group w).reversible.toProbeSum.total x y
      have ba := (ba_single w other read).1
      have vz := (an_group w).cancel ((ag_rows w ba am_refl am_refl).mp (all v xy)) az
        ((an_group w).single pu pi)
      exact (ag_rows w am_refl (am_rev ly) vz).mp xy
    obtain ⟨_,lo⟩ := loss.resolve_left (fun ⟨keep,r,top,_⟩ => no ⟨keep,r,top.1,top.2.1⟩)
    exact (rc_add_zero w lo).mpr (am_trans (data.2.2 p p x b hp np am_refl px pb) bz)
  intro xl
  rcases loss with ⟨keep,r,top,common⟩ | ⟨no,lo⟩
  · obtain ⟨a,s,t,read,pi,all⟩ := fit r l keep top common
    exact .inl ⟨keep,r,top,a,s,t,read,pi,all z xl⟩
  exact .inr ⟨no,x,px,(rc_add_zero w lo).mp xl⟩

theorem bhw_rows (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BOData Q e o (BHwCut Q e o A B h d i G) ∧
      BGeAdd Q e o G (BHwLoss Q e o A B h d) (BHwCut Q e o A B h d i G) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have hits := bhw_data w hA hB mask nh prime
  have eq := fun {p x l z} => bhw_cut (p:=p) (x:=x) (l:=l) (z:=z) w hA hB mask nh prime path
  refine ⟨⟨?_,?_,?_⟩,fun _ _ _ _ hp np px pl => (eq hp np px pl).mp⟩
  · intro p hp np
    obtain ⟨x,px⟩ := data.1 p hp np
    obtain ⟨l,pl⟩ := hits.1 p hp np
    obtain ⟨z,xl⟩ := (an_group w).reversible.toProbeSum.total x l
    exact ⟨z,(eq hp np px pl).mpr xl⟩
  · intro p z hp np pz
    obtain ⟨x,px⟩ := data.1 p hp np
    obtain ⟨l,pl⟩ := hits.1 p hp np
    exact whole_add w (data.2.1 p x hp np px) (.inl (bhw_count pl)) ((eq hp np px pl).mp pz)
  intro p q z t hp np pq pz qt
  have hq := count_move w hp pq
  have nq := fun qo => np (am_trans pq qo)
  obtain ⟨x,px⟩ := data.1 p hp np
  obtain ⟨l,pl⟩ := hits.1 p hp np
  obtain ⟨y,qy⟩ := data.1 q hq nq
  obtain ⟨m,qm⟩ := hits.1 q hq nq
  have xy := data.2.2 p q x y hp np pq px qy
  have lm := hits.2.2 p q l m hp np pq pl qm
  exact (an_group w).single ((ag_rows w xy lm am_refl).mp ((eq hp np px pl).mp pz))
    ((eq hq nq qy qm).mp qt)

#print axioms BHwCut
#print axioms bhw_cut
#print axioms bhw_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
