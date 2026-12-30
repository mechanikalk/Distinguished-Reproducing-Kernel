import BWyErrorBase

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- All readings at positive inputs exist, agree on rows, and are
    counts. The masked column supplies the count at the next power. -/
theorem bwy_error (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hl : rc_count Q e o l) :
    BOData Q e o (BWyError Q e o G r t l) ∧
    ∀ d u, rc_count Q e o d → ¬ SameRow Q d o → BWyError Q e o G r t l d u →
      rc_count Q e o u := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have total : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      ∃ u, BWyError Q e o G r t l d u ∧ rc_count Q e o u := by
    intro d hd nd
    rcases bnp_power_cases w hd nd with ⟨p,k,hp,pd,nk⟩|no
    · rcases bsp_avoid_cases w ht nt hd with keep|miss
      · obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
        obtain ⟨m,hm,dm⟩ := cd_mul w hp.1 hd
        obtain ⟨a,ra,ha⟩ := bmo_pow w hr.1 (rpow_count pd)
        obtain ⟨b,hb,ab⟩ := cd_mul w hr.1 ha
        have rb := rpow_succ ra kj ab
        obtain ⟨x,bx⟩ := data.1 b hb (bmo_live w hr.2.1 rb)
        rcases cd_decide w hm hl with ⟨q,hq,mq⟩|missing
        · obtain ⟨y,ay⟩ := data.1 a ha (bmo_live w hr.2.1 ra)
          have hx := (bpy_column w hA hB mask hr cut path ra ab ay bx).2.1
          obtain ⟨z,_,lx⟩ := cd_mul w hl hx
          obtain ⟨u,hu,qx⟩ := cd_mul w hq hx
          exact ⟨u,.inr ⟨keep,p,k,j,m,b,x,hp,pd,nk,kj,dm,rb,bx,
            .inr ⟨⟨q,hq,mq⟩,z,lx,bhc_assoc w mq qx lx⟩⟩,hu⟩
        exact ⟨o,.inr ⟨keep,p,k,j,m,b,x,hp,pd,nk,kj,dm,rb,bx,
          .inl ⟨missing,am_refl⟩⟩,rc_null am_refl⟩
      exact ⟨o,.inl ⟨.inr miss,am_refl⟩,rc_null am_refl⟩
    exact ⟨o,.inl ⟨.inl no,am_refl⟩,rc_null am_refl⟩
  have count : ∀ d u, rc_count Q e o d → ¬ SameRow Q d o →
      BWyError Q e o G r t l d u → rc_count Q e o u := by
    intro d u hd nd read
    obtain ⟨v,other,hv⟩ := total d hd nd
    exact count_move w hv (bwy_error_same w data hr nd am_refl other read)
  refine ⟨⟨?_,fun _ _ hd nd read => .inl (count _ _ hd nd read),
    fun _ _ _ _ _ nd dn => bwy_error_same w data hr nd dn⟩,count⟩
  intro d hd nd
  obtain ⟨u,read,_⟩ := total d hd nd
  exact ⟨u,read⟩

/-- Read at the caller's power and successor. Uniqueness identifies
    the selected quotient with the reading already present. -/
theorem bwy_error_read (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hl : rc_count Q e o l)
    (hp : CountPrime Q e o p) (pd : rpow_at Q e o p k d) (nk : ¬ SameRow Q k o)
    (kj : IntrinsicSum Q k e j) (dm : am_mul Q e o p d m) (rb : rpow_at Q e o r j b)
    (bx : G b x) (keep : BSpAvoid Q e o t d) (ml : CountDvd Q e o m l)
    (read : BWyError Q e o G r t l d u) :
    ∃ z, am_mul Q e o l x z ∧ am_mul Q e o m u z := by
  obtain ⟨q,hq,mq⟩ := ml
  obtain ⟨v,qx,_⟩ := am_total w (cd_axis w hq) x
  obtain ⟨z,lx,_⟩ := am_total w (cd_axis w hl) x
  have mv := bhc_assoc w mq qx lx
  have other : BWyError Q e o G r t l d v :=
    .inr ⟨keep,p,k,j,m,b,x,hp,pd,nk,kj,dm,rb,bx,.inr ⟨⟨q,hq,mq⟩,z,lx,mv⟩⟩
  have data := (bwy_error w hA hB mask path hr cut ht nt hl).1
  have vu := data.2.2 d d v u (bmo_count w hp.1 pd) (bmo_live w hp.2.1 pd) am_refl other read
  exact ⟨z,lx,am_move w mv am_refl vu am_refl⟩

#print axioms bwy_error
#print axioms bwy_error_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
