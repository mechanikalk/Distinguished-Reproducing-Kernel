import BSimSupply
import BSimSize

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

/-- Read a chain in its original order. Each step keeps its original
    generator u in the update of C and F. A strict replacement x in
    that step supplies all the observations in a new prime interval.
    The next step begins above that interval. -/
def BSimRun (Q : X → X → Prop) (e o A B h k b l t i : X) (C : X → Prop)
    (F G : X → X → Prop) (s : X) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → (X → X → Prop) → X → Prop,
    (∀ j, SameRow Q j o →
      R j (fun _ => False) (fun _ _ => False) (BUCoeff Q e o A B h) t) →
    (∀ i j C F G t s u v x y z,
      R i C F G t → IntrinsicSum Q i e j →
      BUPoint Q e o A B u v → BUFree Q e o A B C u →
      BUSpan Q e o A B C u x → BUFree Q e o A B C x → ¬ BUSpan Q e o A B C x u →
      Within Q e o t s → BSimRange Q e o A B h F G b l t s x y z →
      (∀ c p a n v, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → Within Q e o c l →
        CountPrime Q e o p → BVAt Q e o p z c →
        BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v →
        ∀ g d₁ v₁ v₂ n₁, rc_count Q e o g → am_mul Q e o g l d₁ → Within Q e o d₁ t →
          am_mul Q e o k v v₁ → am_mul Q e o g v₁ v₂ → am_mul Q e o n n n₁ → Box Q e o v₂ n₁) →
      R j (BUSpan Q e o A B C u) (BVInsert Q F u v) (BODiv Q e o G) s) →
    R i C F G s

/-- At every step at once, one lower cutoff works for all upper
    endpoints and all initial prime thresholds. In particular g can
    be fixed after l by taking the initial threshold at least g l. -/
theorem bsim_run (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pick : BVPick Q e o A B i C F) :
    ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b → ¬ SameRow Q b o →
        rc_count Q e o l → rc_count Q e o t → Within Q e o a b → Within Q e o b l →
        ∃ s, rc_count Q e o s ∧ Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s := by
  refine (pick (fun i C F => BVPick Q e o A B i C F ∧
    ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
      ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b → ¬ SameRow Q b o →
        rc_count Q e o l → rc_count Q e o t → Within Q e o a b → Within Q e o b l →
        ∃ s, rc_count Q e o s ∧ Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s) ?_ ?_).2
  · intro i io
    refine ⟨fun _ start _ => start i io,_,bo_begin io,fun _ _ _ => ⟨o,rc_null am_refl,?_⟩⟩
    intro b l t _ _ _ ht _ _
    exact ⟨t,ht,bo_inside w,fun _ start _ => start i io⟩
  rintro i j C F u v ⟨old,G,path,prior'⟩ ij pt free
  have new : BVPick Q e o A B j (BUSpan Q e o A B C u) (BVInsert Q F u v) :=
    fun R start step => step i j C F u v (old R start step) ij pt free
  obtain ⟨chain,list,_⟩ := bv_forget w old
  have closed := (bu_closed w chain).2
  refine ⟨new,_,bo_more path ij,?_⟩
  intro k hk nk
  obtain ⟨a,ha,prior⟩ := prior' k hk nk
  obtain ⟨d,hd,reach⟩ := bsim_supply w hA hB mask nh path list closed ⟨v,pt⟩ free
  obtain ⟨r,hr,size⟩ := bsim_size (F := F) w hA hB mask nh path hk nk
  obtain ⟨m,hm,meet⟩ := bb_middle_after w ha hd
  obtain ⟨n,hn,both⟩ := bb_middle_after w hm hr
  refine ⟨n,hn,?_⟩
  intro b l t hb nb hl ht nb' bl
  obtain ⟨mb,rb,_⟩ := both b nb'
  obtain ⟨ab,db,_⟩ := meet b mb
  obtain ⟨q,hq,tq,run⟩ := prior b l t hb nb hl ht ab bl
  obtain ⟨s,x,y,z,hs,ux,fx,no,range⟩ := reach b l q db hl hq
  have qs := bsim_rise w range hb nb hq bl
  refine ⟨s,hs,within_trans w tq qs,?_⟩
  intro R start step
  exact step i j C F G q s u v x y z (run R start step) ij pt free ux fx no qs range
    (size b l q s x y z rb range)

#print axioms BSimRun
#print axioms bsim_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
