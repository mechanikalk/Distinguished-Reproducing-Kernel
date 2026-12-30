import BMdReturn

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

/-- Read any covered charge by the padded negative part on the
    same indices. This also transports the reading between rows
    agreeing on all positive counts. -/
theorem bws_charge (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (same : BOAgree Q e o F G)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (cover : BACovers Q e o n l)
    (charge : BOScan Q e o (BACharge Q e o F l) o n x) :
    BOScan Q e o (BNpPart Q e o (BNpFlip Q o G) l) o n x := by
  obtain ⟨y,scan⟩ := bo_exists w (bnp_part w (bnp_flip w out) hl) (rc_null am_refl) hn
  refine ba_fold_move w scan (am_rev (bo_prefix w am_refl ?_ charge (bnp_charge w hl cover scan) am_refl))
  intro d j u v hd nd dn dj left right
  obtain ⟨hv,z,jz,sign⟩ := right
  obtain ⟨a,da⟩ := out.1 d hd nd
  have az := out.2.2 d j a z hd nd dj da jz
  have read : BACharge Q e o G l d v := by
    refine ⟨hv,a,da,?_⟩
    rcases sign with ⟨hz,vo⟩|⟨s,t,lz,jv,st⟩
    · exact .inl ⟨count_move w hz (am_rev az),vo⟩
    exact .inr ⟨s,t,am_move w lz am_refl (am_rev az) am_refl,
      am_move w jv (am_rev dj) am_refl am_refl,st⟩
  obtain ⟨b,_,lu⟩ := cd_mul w hl left.1
  obtain ⟨c,_,lv⟩ := cd_mul w hl hv
  have dl := cover d hd nd dn
  exact (am_cancel w nl lu lv).mpr (count_bound_antisymm w
    (bnp_block_term w (fun _ _ g f => .inr (same d _ _ hd nd f g)) hd nd hl hl dl read left lu lv)
    (bnp_block_term w (fun _ _ f g => .inr (am_rev (same d _ _ hd nd f g)))
      hd nd hl hl dl left read lv lu))

#print axioms bws_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
