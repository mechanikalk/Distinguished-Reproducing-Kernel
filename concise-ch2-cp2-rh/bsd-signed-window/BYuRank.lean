import BYuMeet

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

/-- One eventual square bound on one actual layer, at any depth,
    supplies negative columns beyond every finite exclusion. -/
theorem byu_supply (w : rw_marked Q e o f M D P) (core : BYuCore Q e o)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (late : BEAfter Q e o G e k) :
    BXqSupply Q e o (BUCoeff Q e o A B h) := by
  obtain ⟨b,hb,bound⟩ := late
  intro t ht nt
  obtain ⟨α,β,hα,_,hβ,_,choice⟩ := core A B h hA hB mask nh t ht nt
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,hu,βk⟩ := cd_mul w hβ hk
  obtain ⟨l,ue⟩ := plus u e
  have hl := rc_succ hu ue
  obtain ⟨a,ha,ll⟩ := cd_mul w hl hl
  obtain ⟨s,ab⟩ := plus a b
  obtain ⟨x,se⟩ := plus s e
  have hs := count_add w ha hb ab
  have hx := rc_succ hs se
  have sx : Within Q e o s x := ⟨e,count_one w,se⟩
  have ax := within_trans w ⟨b,hb,ab⟩ sx
  have bx := within_trans w ⟨a,ha,an_swap w ab⟩ sx
  obtain ⟨m,hm,αx⟩ := cd_mul w hα hx
  obtain ⟨N,_,mm⟩ := cd_mul w hm hm
  rcases choice i G path k x u l a m N hk hx (roc_live w hs se) βk ue ll ax αx mm with
    ⟨n,z,r,v,hn,nn,xn,_,read,sq,kr,bad⟩|⟨p,hp,_,pt,j,d,y,pow,nj,_,dy,neg⟩
  · exact False.elim (bad (be_read w (bound n z hn nn (within_trans w bx xn) read) am_one_left sq kr))
  exact ⟨p,hp,pt,j,d,y,pow,nj,dy,neg⟩

/-- The test applies at every successor. The depth s giving one
    bound can be different from both i and j. -/
def BYuRank (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ q i j, IntrinsicSum Q e e q → rc_count Q e o i → IntrinsicSum Q i e j →
      (BYuMeet Q e o A B h q i j ↔
        BUIndependent Q e o A B j ∧ BXqSupply Q e o (BUCoeff Q e o A B h))) ∧
    ∀ s G k, BORepeat Q e o (BUCoeff Q e o A B h) s G →
      rc_count Q e o k → BEAfter Q e o G e k →
      BXqSupply Q e o (BUCoeff Q e o A B h) ∧
      ∀ q i j, IntrinsicSum Q e e q → rc_count Q e o i → IntrinsicSum Q i e j →
        (BYuMeet Q e o A B h q i j ↔ BUIndependent Q e o A B j)

theorem byu_rank (w : rw_marked Q e o f M D P) (core : BYuCore Q e o) : BYuRank Q e o := by
  intro A B h hA hB mask nh
  refine ⟨fun _ _ _ => byu_meet w hA hB mask nh,?_⟩
  intro s G k path hk late
  have supply := byu_supply w core hA hB mask nh path hk late
  refine ⟨supply,?_⟩
  intro q i j two hi ij
  have test := byu_meet w hA hB mask nh two hi ij
  exact ⟨fun joint => (test.mp joint).1,fun ind => test.mpr ⟨ind,supply⟩⟩

#print axioms byu_supply
#print axioms BYuRank
#print axioms byu_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
