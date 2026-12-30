import BSzPivot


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

/-- One representative at t gives, for every old represented layer
    whose next threshold divides t, another generator of exactly the
    same extension at that layer. The representative is chosen first. -/
def BSzMeet (Q : X → X → Prop) (e o A B n t : X) (C : X → Prop) (z : X) : Prop :=
  BPoFamily Q e o A B n t z ∧
  ∀ k l u, rc_count Q e o k → BPEven Q e o n k → am_mul Q e o n k l →
    CountDvd Q e o l t → C u → BPoFamily Q e o A B n k u → ¬ BPoFamily Q e o A B n l u →
    ∃ y, BULine Q e o A B z u y ∧ BPoFamily Q e o A B n k y ∧
      ¬ BPoFamily Q e o A B n l y ∧ ¬ C y ∧
      ∀ a, BUSpan Q e o A B C z a ↔ BUSpan Q e o A B C y a

theorem bsz_meet (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (old : BUClosed Q e o A B C) (pole : BPoFamily Q e o A B n t z)
    (free : BUFree Q e o A B C z) : BSzMeet Q e o A B n t C z := by
  refine ⟨pole,?_⟩
  rintro k l u hk ek nk ⟨r,hr,lr⟩ cu pu miss
  have hl := count_mul w prime.1 hk nk
  have deep : BPoFamily Q e o A B n l z := by
    obtain ⟨v,b,a,tz,hb,bv,ha,oa⟩ := pole.2
    obtain ⟨x,lz,_⟩ := am_total w (cd_axis w hl) z
    obtain ⟨d,br,_⟩ := am_total w (ad_axis w bv) r
    have rl := aq_comm w lr (cd_axis w hr)
    exact ⟨pole.1,x,d,a,lz,whole_mul w hb (.inl hr) br,
      am_compose w br (bhc_assoc w rl lz tz) bv,ha,oa⟩
  have base : BPoFamily Q e o A B n k z := ⟨pole.1,bin_layer_sub w prime (.inl hk) nk deep.2⟩
  obtain ⟨y,line,py,flip,fresh,same⟩ := bsz_pivot_flip w two prime hA hB (.inl hk) ek nk
    old cu pu miss base free
  exact ⟨y,line,py,fun yes => (flip.mp yes) deep,fresh.1,same⟩

/-- Test strict descent only with witnesses meeting the fixed threshold
    and all the old layers below it. -/
def BSzDrop (Q : X → X → Prop) (e o A B n t : X) (C : X → Prop) (x : X) : Prop :=
  ¬ C x ∧ ∀ y, BUSpan Q e o A B C x y → ¬ C y →
    ∃ z, BUSpan Q e o A B C y z ∧ ¬ C z ∧ ¬ BUSpan Q e o A B C z y ∧
      BSzMeet Q e o A B n t C z

theorem bsz_drop (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (reach : BInReach Q e o A B n t) (old : BUClosed Q e o A B C)
    (pt : BULive Q e o A B x) : BUFree Q e o A B C x ↔ BSzDrop Q e o A B n t C x := by
  constructor
  · intro free
    refine ⟨free.1,?_⟩
    intro y xy cy
    obtain ⟨v,yv,cv,no⟩ := free.2 y xy cy
    have pv := (bu_span w old pt).1 v (bu_nested xy yv)
    obtain ⟨z,pz,vz,fz⟩ := reach.2 C v old pv (bu_replace free (bu_nested xy yv) cv)
    exact ⟨z,bu_nested yv vz,fz.1,fun zy => no (bu_nested vz zy),
      bsz_meet w two prime hA hB old pz fz⟩
  intro drop
  refine ⟨drop.1,?_⟩
  intro y xy cy
  obtain ⟨z,yz,cz,no,_⟩ := drop.2 y xy cy
  exact ⟨z,yz,cz,no⟩

/-- At every fixed cutoff use one common representative, even for
    the further strict drops required by the original freedom test. -/
theorem bsz_rank (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (reach : BInReach Q e o A B n t)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j) :
    BUIndependent Q e o A B j ↔ ∃ C z, BUChain Q e o A B s C ∧
      BSzMeet Q e o A B n t C z ∧ BSzDrop Q e o A B n t C z := by
  constructor
  · intro yes
    obtain ⟨C,x,chain,pt,interval⟩ := (bu_advance w hs sj).mp yes
    have old := (bu_closed w chain).2
    obtain ⟨z,pz,_,fresh⟩ := reach.2 C x old pt ((bu_interval w old pt).mpr interval)
    exact ⟨C,z,chain,bsz_meet w two prime hA hB old pz fresh,
      (bsz_drop w two prime hA hB reach old pz.1).mp fresh⟩
  rintro ⟨C,z,chain,meet,drop⟩
  have pt := meet.1.1
  exact ⟨_,bu_more chain sj pt
    ((bsz_drop w two prime hA hB reach (bu_closed w chain).2 pt).mpr drop)⟩

#print axioms BSzMeet
#print axioms bsz_meet
#print axioms BSzDrop
#print axioms bsz_drop
#print axioms bsz_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
