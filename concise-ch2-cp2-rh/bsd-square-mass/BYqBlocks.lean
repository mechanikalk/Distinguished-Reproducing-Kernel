import BYqJoin
import BYqBase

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

/-- For each m avoiding the mask and q, a cutoff m² z supports
    a disjoint contribution u with m² z ≤ l u². The multiplier is
    independent of the number of prime factors. -/
theorem byq_blocks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hq : CountPrime Q e o q) (keep : ¬ CountDvd Q e o q h)
    (two : IntrinsicSum Q e e b) (bq : Smaller Q e o b q) :
    ∃ l, rc_count Q e o l ∧ ¬ SameRow Q l o ∧
      ∀ m, rc_count Q e o m → ¬ SameRow Q m o → BSpAvoid Q e o h m →
        BSpAvoid Q e o q m → ∀ z r n, rc_count Q e o z → ¬ SameRow Q z o →
          am_mul Q e o m m r → am_mul Q e o r z n →
          BYqMass Q e o (BUCoeff Q e o A B h) q l m n := by
  have data := bu_data w (bu_law w hA hB hh)
  obtain ⟨l,hl,nl,base⟩ := byq_base w hq data (bu_start am_refl am_refl)
    (byp_band w hA hB hh hq keep two bq)
  refine ⟨l,hl,nl,?_⟩
  intro m hm nm
  obtain ⟨_,prod⟩ := data.1 m hm nm
  refine prod (fun a _ => BSpAvoid Q e o h a → BSpAvoid Q e o q a →
    ∀ z r n, rc_count Q e o z → ¬ SameRow Q z o → am_mul Q e o a a r →
      am_mul Q e o r z n → BYqMass Q e o (BUCoeff Q e o A B h) q l a n) ?_ ?_
  · intro a _ ae _ _ _ z r n hz nz aa rz
    have ha := count_move w (count_one w) (am_rev ae)
    have na : ¬ SameRow Q a o := fun ao => am_one_live w (am_trans (am_rev ae) ao)
    obtain ⟨H,u,v,t,part,scan,uu,lv,nt⟩ := base n
      (count_mul w (count_mul w ha ha aa) hz rz) (aq_live w rz (aq_live w aa na na) nz)
    refine ⟨H,u,v,t,⟨part.1,?_⟩,scan,uu,lv,nt⟩
    intro i y hi ni iy
    rcases part.2 i y hi ni iy with yo|⟨im,size⟩
    · exact .inl yo
    refine .inr ⟨?_,size⟩
    intro x v hx xx
    exact Iff.trans (show CountDvd Q e o a x ↔ CountDvd Q e o e x from
      ⟨fun div => cd_move w div ae am_refl,fun div => cd_move w div (am_rev ae) am_refl⟩)
      (im x v hx xx)
  intro p k d a x _ _ _ block _ ih _ good safe z r n hz nz xx rz
  obtain ⟨hd,_,_,_,_,pd,_,_⟩ := bx_block_info w block
  obtain ⟨hp,_,_,ha,_,da⟩ := id block
  have px := cd_trans w pd (show CountDvd Q e o d x from ⟨a,ha,da⟩)
  have ax : CountDvd Q e o a x := ⟨d,hd,aq_comm w da (cd_axis w ha)⟩
  have prev := ih (fun _ prime div => good _ prime (cd_trans w div ax))
    (fun _ prime div => safe _ prime (cd_trans w div ax))
  obtain ⟨g,_,dd⟩ := cd_mul w hd hd
  obtain ⟨s,hs,aa⟩ := cd_mul w ha ha
  obtain ⟨u,hu,sz⟩ := cd_mul w hs hz
  obtain ⟨v,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨t,_,pz⟩ := cd_mul w hp.1 hz
  obtain ⟨_,_,ps⟩ := cd_mul w hp.1 hs
  have st := bhc_assoc w (aq_comm w ps (cd_axis w hs)) pz (am_compose w ps sz pu)
  have gu := bhc_assoc w (aq_quad w da da dd aa xx) sz rz
  exact byq_join w hA hB hh hq.1 hl block (good p hp px) (safe p hp px) dd hu pu gu
    (prev t s v (count_mul w hp.1 hz pz) (aq_live w pz hp.2.1 nz) aa st)
    (prev z s u hz nz aa sz)

#print axioms byq_blocks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
