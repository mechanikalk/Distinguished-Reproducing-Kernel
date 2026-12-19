import HYCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h k x y : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N U V W : (X × (α → X)) × (X × (α → X))}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- If only one listed entry can contribute, membership determines
    which summand to keep at each insertion. -/
theorem hy_pick (w : rw_marked Q e o f M D P) {T : X → X → Prop}
    (idx : IndexSum Q o S G) (sh : S h) (val : G T x)
    (hit : ∀ t, T h t → SameRow Q t y)
    (off : ∀ g, S g → ¬ g = h → ∀ t, T g t → SameRow Q t o) :
    SameRow Q x y := by
  refine (idx (fun S G => (∀ g, S g → ¬ g = h → ∀ t, T g t → SameRow Q t o) →
    ∀ x, G T x → (S h → SameRow Q x y) ∧ (¬ S h → SameRow Q x o))
    ?_ ?_ off x val).1 sh
  · rintro _ _ rfl
    exact ⟨fun bad => bad.elim,fun _ => am_refl⟩
  rintro S G i ih fresh diff t ⟨a,b,old,last,ab⟩
  obtain ⟨keep,blank⟩ := ih (fun g sg => diff g (.inl sg)) a old
  have drop : ¬ i = h → SameRow Q t a := fun ne =>
    am_rev ((rc_add_zero w (diff i (.inr rfl) ne b last)).mp ab)
  constructor
  · rintro (prev|eq)
    · have ne : ¬ i = h := by
        intro same
        cases same
        exact fresh prev
      exact am_trans (drop ne) (keep prev)
    cases eq
    exact am_trans (am_rev ((rc_add_zero w (blank fresh)).mp (an_swap w ab))) (hit b last)
  intro miss
  exact am_trans (drop (fun eq => miss (.inr eq.symm))) (blank (fun prev => miss (.inl prev)))

/-- Against any representative at a listed eigenvalue the aggregate
    has exactly the reading of the seed. -/
theorem hy_hit (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HOSpace Q e o F R N) (list : HYList Q e o S G k)
    (sum : HYSum Q e o F R N G W) (sh : S h)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h U V) :
    HMRead Q e o F e W N U := by
  intro x y wu nu
  have ru := ho_valid ev.1.1.1
  obtain ⟨⟨t,val⟩,same⟩ := sum.2 U ru
  refine am_move w am_one_left am_refl am_refl
    (am_trans (same x t wu val) (hy_pick w list.1 sh val ?_ ?_))
  · rintro b ⟨_,_,_,other,part,bu⟩
    exact (hw_exchange w idx seed other ev part).2.2 b y bu nu
  rintro g sg ne b ⟨Y,_,_,other,part,bu⟩
  have diff : ¬ SameRow Q g h := fun gh => ne (list.2.1 g h sg sh gh)
  obtain ⟨_,yu⟩ := ht_pair_total w idx (ho_valid other.1.1.1) ru
  have zero := ht_orthogonal w idx (hk_full w idx (hm_full w idx other)).1
    (hk_full w idx (hm_full w idx ev)).1 diff yu
  obtain ⟨_,scale⟩ := part.2.1
  exact (am_zero w (scale U ru _ _ yu bu)).mpr (.inr zero)

#print axioms hy_pick
#print axioms hy_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
