import BJtReturn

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

/-- Split both outputs of the same scan. Only the hits visited by
    that scan require a decision, as in bqp_partition. -/
theorem bqt_split (w : rw_marked Q e o f M D P)
    (read : CountRead Q e o H' n c u)
    (test : ∀ t, BQSeen Q e o H' n t → C t ∨ ¬ C t) :
    ∃ a b v z, CountRead Q e o (fun t => H' t ∧ C t) n a v ∧
      CountRead Q e o (fun t => H' t ∧ ¬ C t) n b z ∧
      IntrinsicSum Q a b c ∧ IntrinsicSum Q v z u := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have plus := grp.reversible.toProbeSum.total
  refine read (fun i j k => Within Q e o i n → ∃ a b v z,
    CountRead Q e o (fun t => H' t ∧ C t) i a v ∧
    CountRead Q e o (fun t => H' t ∧ ¬ C t) i b z ∧
    IntrinsicSum Q a b j ∧ IntrinsicSum Q v z k) ?_ ?_ ⟨o,rc_null am_refl,(zero n).2⟩
  · intro i j k io jo ko _
    exact ⟨j,o,k,o,count_read_start io jo ko,count_read_start io am_refl am_refl,
      (zero j).2,(zero k).2⟩
  intro x y j k l m hx ih xy step yn
  obtain ⟨a,b,v,z,left,right,ab,vz⟩ := ih (within_trans w ⟨e,count_one w,xy⟩ yn)
  rcases step with ⟨hy,jl,km⟩|⟨ny,jl,km⟩
  · rcases test y ⟨rc_succ hx xy,roc_live w hx xy,yn,hy⟩ with hit|miss
    · obtain ⟨a',aa⟩ := plus a e
      obtain ⟨v',vv⟩ := plus v y
      exact ⟨a',b,v',z,count_read_next hx left xy (.inl ⟨⟨hy,hit⟩,aa,vv⟩),
        count_read_next hx right xy (.inr ⟨fun h => h.2 hit,am_refl,am_refl⟩),
        bp_swap w ab jl aa,bp_swap w vz km vv⟩
    obtain ⟨b',bb⟩ := plus b e
    obtain ⟨z',zz⟩ := plus z y
    exact ⟨a,b',v,z',count_read_next hx left xy (.inr ⟨fun h => miss h.2,am_refl,am_refl⟩),
      count_read_next hx right xy (.inl ⟨⟨hy,miss⟩,bb,zz⟩),
      az_rotate w ab bb jl,az_rotate w vz zz km⟩
  exact ⟨a,b,v,z,count_read_next hx left xy (.inr ⟨fun h => ny h.1,am_refl,am_refl⟩),
    count_read_next hx right xy (.inr ⟨fun h => ny h.1,am_refl,am_refl⟩),
    (ag_rows w am_refl am_refl jl).mp ab,(ag_rows w am_refl am_refl km).mp vz⟩

#print axioms bqt_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
