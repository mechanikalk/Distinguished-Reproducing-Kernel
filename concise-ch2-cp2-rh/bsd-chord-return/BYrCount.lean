import BYrMarks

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

/-- Keep the old and new lists together at an actual adjoining. -/
theorem byr_next (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e p) (three : IntrinsicSum Q p e q)
    (marks : BYrMarks Q e o A B s C F G) (path : BCuList Q e o A B i G)
    (ie : IntrinsicSum Q i e n) (pow : rpow_at Q e o q s n)
    (sk : IntrinsicSum Q s e k) (pt : BUPoint Q e o A B x b) (free : BUFree Q e o A B C x) :
    ∃ H m N l, BYrMarks Q e o A B k (BUSpan Q e o A B C x) (BVInsert Q F x b) H ∧
      BCuList Q e o A B m H ∧ IntrinsicSum Q m e N ∧ rpow_at Q e o q k N ∧
      IntrinsicSum Q n n l ∧ IntrinsicSum Q l n N ∧
      (∃ y, IntrinsicSum Q y b o ∧ BYrTriple Q e o A B x y b G H) ∧
      ∀ a c, G a c → H a c := by
  have rq := cd_axis w (rc_succ (rc_succ (count_one w) two) three)
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨y,by'⟩ := grp.reversible.onto b o
  have yb := an_swap w by'
  obtain ⟨j,ni⟩ := plus n i
  obtain ⟨l,nn⟩ := plus n n
  obtain ⟨m,li⟩ := plus l i
  have je := (rc_add_step w ie ni).mp nn
  obtain ⟨N,qn,_⟩ := am_total w rq n
  have ln := ad_right w grp three ((ri_double w two).mpr nn) am_one_left qn
  have closed := (bu_closed w (bv_forget w (byr_pick marks)).1).2
  obtain ⟨H,new,rule⟩ := byr_triple w hA hB mask nh closed pt free yb path
    (byr_marks w marks).2.1 ie ni je li
  exact ⟨H,m,N,l,fun R start more =>
    more s k C F G H x b y (marks R start more) sk pt free yb rule,new,
    (rc_add_step w ie li).mp ln,rpow_succ pow sk qn,nn,ln,⟨y,yb,rule⟩,
    fun a c hit => (rule a c).mpr (.inl (.inl (.inl (.inl hit))))⟩

/-- With the one empty mark included, each free adjoining triples
    the count. Both signs have to survive on the same chosen chain. -/
theorem byr_count (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e p) (three : IntrinsicSum Q p e q)
    (pick : BVPick Q e o A B s C F) :
    ∃ G i n, BYrMarks Q e o A B s C F G ∧ BCuList Q e o A B i G ∧
      IntrinsicSum Q i e n ∧ rpow_at Q e o q s n := by
  have rq := cd_axis w (rc_succ (rc_succ (count_one w) two) three)
  have grp := an_group w
  refine pick (fun s C F => ∃ G i n, BYrMarks Q e o A B s C F G ∧
    BCuList Q e o A B i G ∧ IntrinsicSum Q i e n ∧ rpow_at Q e o q s n) ?_ ?_
  · intro i io
    exact ⟨fun _ _ => False,o,e,fun _ start _ => start i io,bcu_empty am_refl,
      (grp.reversible.toProbeSum.zero (ra_origin w) e).1,
      (rpow_zero_iff w rq io).mpr am_refl⟩
  rintro s k C F x b ⟨G,i,n,marks,path,ie,pow⟩ sk pt free
  obtain ⟨H,m,N,_,next,list,me,power,_⟩ := byr_next w hA hB mask nh two three
    marks path ie pow sk pt free
  exact ⟨H,m,N,next,list,me,power⟩

#print axioms byr_next
#print axioms byr_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
