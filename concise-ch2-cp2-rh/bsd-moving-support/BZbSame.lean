import BZbPole
import BZbWindow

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- No one positive exceptional support works for every allowed
    replacement of a nonempty second list, even with the first fixed. -/
theorem bzb_no_common (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BVPick Q e o A B i C F) (second : BVPick Q e o A B j H' R)
    (nj : ¬ SameRow Q j o) (sum : IntrinsicSum Q i j k) :
    ¬ ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      ∀ U J, BYySub Q e o A B j H' R U J →
        BZbMarks Q e o A B h r (fun x y => F x y ∨ J x y) G := by
  rintro ⟨r,hr,nr,all⟩
  obtain ⟨p,_,hp,_,skip⟩ := bv_witness w (bv_keep hr nr)
  obtain ⟨U,J,sub,forced⟩ := bzb_pole w hA hB mask nh path first second nj sum hp.1 hp.2.1
  exact skip (forced r hr (all U J sub) p hp (cd_self w hp.1))

/-- The last weight in the middle-scan identity is exactly the
    surviving count at the same prime. -/
theorem bzb_same (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (marks : BZbMarks Q e o A B h r F G) :
    ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →
      ∃ c d, BARead Q e o A B p F c d ∧
        (∀ x, BLWeight Q e o G p x → SameRow Q x c) ∧
        ∀ a s u z t, rc_count Q e o a → IntrinsicSum Q a e p →
          BOTotal Q e o G p u →
          BOScan Q e o (BLRest Q e o G (BLWeight Q e o G) p) o a s →
          BOTotal Q e o (BLIndex Q) p z → IntrinsicSum Q s c t → IntrinsicSum Q u t z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have coeff := bl_data w data
  have ret := bl_reproduce w data unit
  intro p hp skip
  obtain ⟨_,c,d,v,obs,pv,cv,_⟩ := marks p hp skip
  have identify : ∀ x, BLWeight Q e o G p x → SameRow Q x c :=
    fun _ px => (an_group w).cancel (bl_prime w data unit coeff ret hp pv px) (an_swap w cv) am_refl
  exact ⟨c,d,obs,identify,fun _ _ _ _ _ => bl_cells w data unit coeff ret hp identify⟩

/-- Changing the permitted length in a late failure cannot change
    the first multiplier. The order alone determines it. -/
theorem bzb_unique (w : rw_marked Q e o f M D P)
    (left : BZbLeast Q e o m n r t G) (right : BZbLeast Q e o m n r s G) :
    SameRow Q t s := by
  obtain ⟨u,x,rt,tx,miss⟩ := left.2.2.1
  obtain ⟨v,y,rs,sy,bad⟩ := right.2.2.1
  exact count_bound_antisymm w
    ((bds_bound w (.inl left.1) right.1).resolve_left
      (fun st => bad (left.2.2.2 s v y right.1 right.2.1 st rs sy)))
    ((bds_bound w (.inl right.1) left.1).resolve_left
      (fun ts => miss (right.2.2.2 t u x left.1 left.2.1 ts rt tx)))

#print axioms bzb_no_common
#print axioms bzb_same
#print axioms bzb_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
