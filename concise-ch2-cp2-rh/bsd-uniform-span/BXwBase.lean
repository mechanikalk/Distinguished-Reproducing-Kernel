import BXwRead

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

/-- Every nonempty earlier chain has arbitrarily large actual old
    charges. The same old marks work at every depth. -/
theorem bxw_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (chain : BUChain Q e o A B j C) (nj : ¬ SameRow Q j o) (ha : rc_count Q e o a) :
    ∃ s F, rc_count Q e o s ∧ BCuList Q e o A B a F ∧
      (∀ x t, F x t → BCeGate Q e o d s x t ∧ C x) ∧
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BXwRead Q e o A B p i a F G) := by
  have reach : BInReach Q e o A B d d :=
    ⟨fun _ hit => hit,fun _ _ => bpo_span w two prime hA hB mask nh⟩
  have supply : ∃ F, BCuList Q e o A B a F ∧ ∀ x t, F x t → C x ∧ BPoAt Q e o d d x := by
    refine (chain (fun i H => BUChain Q e o A B i H ∧
      (¬ SameRow Q i o → ∃ F, BCuList Q e o A B a F ∧
        ∀ x t, F x t → H x ∧ BPoAt Q e o d d x))
      (fun _ io => ⟨bu_begin io,fun ne => (ne io).elim⟩) ?_).2 nj
    rintro i l H y ⟨old,_⟩ il pt free
    obtain ⟨F,list,_,_,_,_,all⟩ := bsg_many w reach (bu_closed w old).2 ha pt free
    exact ⟨bu_more old il pt free,fun _ =>
      ⟨F,list,fun x t hit => ⟨(all x t hit).1,(all x t hit).2.1⟩⟩⟩
  obtain ⟨F,list,all⟩ := supply
  obtain ⟨s,hs,as',bs,inside⟩ := bce_cover w hA hB list
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine ⟨s,F,hs,list,fun x t hit => ⟨⟨inside x t hit,(all x t hit).2⟩,(all x t hit).1⟩,
    bv_map (bv_join w (bv_keep hh nh) (bce_wide w hs)) ?_⟩
  exact fun _ hp both => ⟨both.1,
    fun _ _ path => bxw_read w hs as' bs mask hp both.1 both.2 list inside path⟩

#print axioms bxw_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
