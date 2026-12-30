import BYqPart
import BYqImage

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

/-- The stride and the entry multiplier come from the same prime power. -/
theorem byq_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (fac : BBFactors Q e o F)
    (hq : rc_count Q e o q) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (pq : ¬ CountDvd Q e o p q) (pm : ¬ CountDvd Q e o p m)
    (pow : rpow_at Q e o p k d) (nk : ¬ SameRow Q k o)
    (dd : am_mul Q e o d d g) (dm : am_mul Q e o d m a)
    (col : rpow_at Q e o p j c) (choice : SameRow Q c g ∨ am_mul Q e o p c g)
    (hit : BSmSize Q e o F c x)
    (part : BYqPart Q e o F (BYqImage Q e o q m) H)
    (hn : rc_count Q e o n) (cn : am_mul Q e o c n N)
    (scan : BOScan Q e o H o n u) :
    ∃ G v, BYqPart Q e o F (fun y => BYqImage Q e o q a y ∧
      ∃ i, rc_count Q e o i ∧ ¬ CountDvd Q e o p i ∧ am_mul Q e o c i y) G ∧
      BOScan Q e o G o N v ∧ am_mul Q e o x u v := by
  have hc := bmo_count w hp.1 col
  have nc := bmo_live w hp.2.1 col
  have row := bk_stride w part.1 hc nc
  obtain ⟨s,read⟩ := bo_exists w row (rc_null am_refl) (count_mul w hc hn cn)
  have us := bk_same w part.1 scan (bds_stride w part.1 hc nc hn cn read)
  obtain ⟨v,xs,total⟩ := bmd_slice_scan w hit.1 read
  refine ⟨_,v,⟨bmd_slice_data w row hit.1,?_⟩,total,am_move w xs am_refl (am_rev us) am_refl⟩
  rintro y z _ ny ⟨b,(⟨i,hi,ci,ib⟩|⟨_,bo⟩),xb⟩
  · have ni : ¬ SameRow Q i o := fun io => ny ((am_zero w ci).mpr (.inr io))
    rcases part.2 i b hi ni ib with bo|⟨image,entry⟩
    · exact .inl ((am_zero w xb).mpr (.inr bo))
    have pi' := byq_image_fresh w hq hm image hp pq pm
    exact .inr ⟨⟨byq_image_step w hq hm hi image hp pq pm pow nk hc dd choice dm ci,
      i,hi,pi',ci⟩,bmd_slice_size w data fac hp col hi ni pi' ci hit entry xb⟩
  exact .inl ((am_zero w xb).mpr (.inr bo))

theorem byq_separate (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (pc : am_mul Q e o p c g) (ci : am_mul Q e o c i y)
    (pi' : ¬ CountDvd Q e o p i) (hj : rc_count Q e o j)
    (gj : am_mul Q e o g j y) : False := by
  obtain ⟨v,_,pj⟩ := cd_mul w hp.1 hj
  have cv := bhc_assoc w (aq_comm w pc (cd_axis w hc)) pj gj
  exact pi' ⟨j,hj,am_move w pj am_refl am_refl ((am_cancel w nc cv ci).mpr am_refl)⟩

#print axioms byq_stride
#print axioms byq_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
