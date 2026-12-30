import BCnResidue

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The average test can be read on every covered finite interval. -/
theorem bcn_average_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hn : rc_count Q e o n) (cover : BACovers Q e o n l) :
    ∃ a, BOTotal Q e o (BSpSlice Q e o G l) n a := by
  have both : ∃ x a, BOScan Q e o (BSpSlice Q e o G l) o n x ∧
      BOTotal Q e o (BSpSlice Q e o G l) n a := by
    refine rc_induct hn (fun i => Within Q e o i n →
      ∃ x a, BOScan Q e o (BSpSlice Q e o G l) o i x ∧
        BOTotal Q e o (BSpSlice Q e o G l) i a) ?_ ?_ (bo_inside w)
    · exact fun _ io _ => ⟨o,o,bo_start io am_refl,bo_start io am_refl⟩
    intro i j hi ih ij jn
    obtain ⟨x,a,first,second⟩ := ih (within_trans w ⟨e,count_one w,ij⟩ jn)
    have hj := rc_succ hi ij
    have nj := roc_live w hi ij
    obtain ⟨q,hq,jq⟩ := cover j hj nj jn
    obtain ⟨v,jv⟩ := data.1 j hj nj
    obtain ⟨z,qv,_⟩ := am_total w (cd_axis w hq) v
    obtain ⟨y,xz⟩ := (an_group w).reversible.toProbeSum.total x z
    obtain ⟨b,ay⟩ := (an_group w).reversible.toProbeSum.total a y
    have hit : BSpSlice Q e o G l j z := ⟨q,v,hq,jq,jv,qv⟩
    have scan := bo_next hi first ij (.inl ⟨cd_zero w hj am_refl,z,hit,xz⟩)
    exact ⟨y,b,scan,bo_next hi second ij (.inl ⟨cd_zero w hj am_refl,y,scan,ay⟩)⟩
  obtain ⟨_,a,_,read⟩ := both
  exact ⟨a,read⟩

/-- Removing one copy of p in the clearing count leaves a factor
    prime to p. Divisibility of the full sum then detects the last cell. -/
theorem bcn_decide (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : CountPrime Q e o p)
    (hm : rc_count Q e o m) (miss : ¬ CountDvd Q e o p m) (pm : am_mul Q e o p m l)
    (px : G p x) (cx : IntrinsicSum Q c x p)
    (test : BPEven Q e o p x ↔ SameRow Q x o)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) p a) :
    BPEven Q e o p a ↔ SameRow Q c p := by
  obtain ⟨y,mx,_⟩ := am_total w (cd_axis w hm) x
  obtain ⟨z,ev,zy⟩ := bcn_residue w data hp hm pm px mx mean
  constructor
  · intro yes
    have ey := bp_even_diff w yes ev (an_swap w zy)
    have ex := (bp_even_product w hp (.inl hm) (data.2.1 p x hp.1 hp.2.1 px) mx ey).resolve_left
      (fun em => miss (bp_even_count w hp hm em))
    exact (rc_add_zero w (test.mp ex)).mp cx
  intro cp
  have co := (rc_add_zero w (show SameRow Q o o from am_refl)).mpr cp
  have ex := test.mpr ((an_group w).cancel cx co am_refl)
  have xm := aq_comm w mx (am_star_axis w (whole_real w (data.2.1 p x hp.1 hp.2.1 px)))
  exact bp_even_add w ev (bp_even_times w ex (.inl hm) xm) zy

#print axioms bcn_average_read
#print axioms bcn_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
