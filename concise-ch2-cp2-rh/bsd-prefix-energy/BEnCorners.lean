import BRcReturn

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

/-- The prescribed corner relation has a signed list of the forced size.
    The list agrees pointwise at every step, including the copied side. -/
theorem ben_corners (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (corners : BCuCorners Q e o A B i C F R) :
    ∃ b l S, BCuList Q e o A B b S ∧ (∀ x y, S x y ↔ R x y) ∧
      IntrinsicSum Q b e l ∧ rpow_at Q e o q i l := by
  refine (corners (fun i C F R => BCuCorners Q e o A B i C F R ∧
    ∃ b l S, BCuList Q e o A B b S ∧ (∀ x y, S x y ↔ R x y) ∧
      IntrinsicSum Q b e l ∧ rpow_at Q e o q i l) ?_ ?_).2
  · intro j jo
    exact ⟨fun _ start _ => start j jo,o,e,fun _ _ => False,bcu_empty am_refl,
      fun _ _ => ⟨fun h => h,fun h => h⟩,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
      (rpow_zero_iff w (cd_axis w (rc_succ (count_one w) two)) jo).mpr am_refl⟩
  rintro j k H I T U x c y ⟨prev,b,l,S,path,same,be,pow⟩ jk pt free yc rule
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,lb⟩ := plus l b
  obtain ⟨n,ll⟩ := plus l l
  have closed := (bu_closed w (bv_forget w (bcu_pick prev)).1).2
  have inside : ∀ u v, S u v → H u :=
    fun u v hit => (bcu_inside w prev).2 u v ((same u v).mp hit)
  obtain ⟨V,list,step⟩ := bcu_double w hA hB mask nh closed pt free.1 yc path inside be lb
  refine ⟨fun W start more => more j k H I T U x c y (prev W start more) jk pt free yc rule,
    m,n,V,list,?_,(rc_add_step w be lb).mp ll,rpow_succ pow jk ((ri_double w two).mpr ll)⟩
  intro a d
  constructor
  · intro hit
    apply (rule a d).mpr
    rcases (step a d).mp hit with (old|last)|⟨u,v,z,t,g,r,uv,chord,az,dt⟩
    · exact .inl (.inl ((same a d).mp old))
    · exact .inl (.inr last)
    exact .inr ⟨u,v,z,t,g,r,(same u v).mp uv,chord,az,dt⟩
  intro hit
  apply (step a d).mpr
  rcases (rule a d).mp hit with (old|last)|⟨u,v,z,t,g,r,uv,chord,az,dt⟩
  · exact .inl (.inl ((same a d).mpr old))
  · exact .inl (.inr last)
  exact .inr ⟨u,v,z,t,g,r,(same u v).mpr uv,chord,az,dt⟩

#print axioms ben_corners
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
