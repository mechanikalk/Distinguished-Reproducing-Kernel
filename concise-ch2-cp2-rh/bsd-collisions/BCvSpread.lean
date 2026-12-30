import BCvGain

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

/-- A saving of one part at the retained primes suffices. The size
    threshold and the mask are fixed before choosing the magnification.
    The same argument works for the ratios 2/3 and 3/4. -/
theorem bcv_spread (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e i)
    (hu : rc_count Q e o u) (uv : IntrinsicSum Q u e v)
    (localBound : BVOutside Q e o (fun p =>
      ∀ a z r l, ¬ CountDvd Q e o p h → BUCoeff Q e o A B h p a →
        am_mul Q e o v a z → IntrinsicSum Q p i r → am_mul Q e o u r l → Box Q e o z l)) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      BVOutside Q e o (fun p =>
        ∀ n x z l, rc_count Q e o n → ¬ SameRow Q n o → CountDvd Q e o p n →
          BUCoeff Q e o A B h n x → am_mul Q e o s x z → am_mul Q e o d n l →
          Box Q e o z l) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hi := rc_succ (count_one w) two
  have hv := rc_succ hu uv
  obtain ⟨q,hq,uq⟩ := cd_mul w hu hi
  obtain ⟨g,qv⟩ := plus q v
  have hg := count_add w hq hv qv
  obtain ⟨j,twice⟩ := plus g g
  have hj := count_add w hg hg twice
  obtain ⟨c,hc,nc,cover⟩ := count_common_multiple w hj
  obtain ⟨d,sum⟩ := plus u v
  obtain ⟨t,vv⟩ := plus v v
  have dt := defect_assoc w (an_swap w sum) uv vv
  have hd := count_add w hu hv sum
  have nd := roc_live w hu uv
  have live : ¬ SameRow Q d o := fun zero =>
    read_no_back w (show Smaller Q e o u d from ⟨v,hv,nd,sum⟩)
      ⟨u,hu,(ag_rows w (am_rev zero) am_refl am_refl).mp
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) u).1⟩
  refine ⟨d,t,hd,live,dt,
    bv_map (bv_join w localBound (bv_join w (bv_keep hh nh) (bv_keep hc nc))) ?_⟩
  rintro p hp ⟨save,keep,miss⟩ n x z l hn nn pn nx tx dn
  obtain ⟨a,ha,_,ja⟩ := (bds_bound w (.inl hp.1) hj).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  exact bcv_gain w hA hB hh hp keep hn nn pn two hu uv vv uq qv twice ⟨a,ha,ja⟩
    (fun a b r l => save a b r l keep) nx z d l tx sum dn

/-- A nonzero whole value stays nonzero off one finite support. -/
theorem bcv_nonzero (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (nx : ¬ SameRow Q x o) :
    BVOutside Q e o (fun p => ¬ BVNull Q e o p x) := by
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  refine bv_map (bv_separate w (zr_whole w hx) (zr_whole w ho) nx) ?_
  intro p hp apart zero
  exact apart o ⟨x,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1,zero⟩
    (bv_equal w hp am_refl)

#print axioms bcv_spread
#print axioms bcv_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
