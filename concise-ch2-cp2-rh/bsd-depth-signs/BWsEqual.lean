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

/-- Changing an entry between nonnegative values contributes zero on
    both sides. Only the negative entries need to agree in the prefix. -/
theorem bws_equal (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (_hn : rc_count Q e o n) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (cover : BACovers Q e o n l)
    (same : ∀ d a b, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      F d a → G d b → SameRow Q a b ∨ (rc_count Q e o a ∧ rc_count Q e o b))
    (left : BOScan Q e o (BACharge Q e o F l) o n x)
    (right : BOScan Q e o (BACharge Q e o G l) o n y) : SameRow Q x y := by
  refine bo_prefix w am_refl ?_ left right am_refl
  intro d j u v hd nd dn dj pay read
  obtain ⟨hv,z,jz,sign⟩ := read
  obtain ⟨a,da⟩ := data.1 d hd nd
  obtain ⟨b,db⟩ := out.1 d hd nd
  have bz := out.2.2 d j b z hd nd dj db jz
  have charge : BACharge Q e o G l d v := by
    refine ⟨hv,b,db,?_⟩
    rcases sign with ⟨hz,vo⟩|⟨s,t,lz,jv,st⟩
    · exact .inl ⟨count_move w hz (am_rev bz),vo⟩
    exact .inr ⟨s,t,am_move w lz am_refl (am_rev bz) am_refl,
      am_move w jv (am_rev dj) am_refl am_refl,st⟩
  rcases same d a b hd nd dn da db with ab|⟨ha,hb⟩
  · have agree : ∀ r s, F d r → G d s → SameRow Q r s := fun r s dr ds =>
      am_trans (data.2.2 d d r a hd nd am_refl dr da)
        (am_trans ab (out.2.2 d d b s hd nd am_refl db ds))
    obtain ⟨i,_,lu⟩ := cd_mul w hl pay.1
    obtain ⟨k,_,lv⟩ := cd_mul w hl hv
    have dl := cover d hd nd dn
    exact (am_cancel w nl lu lv).mpr (count_bound_antisymm w
      (bnp_block_term w (fun _ _ g f => .inr (agree _ _ f g)) hd nd hl hl dl charge pay lu lv)
      (bnp_block_term w (fun _ _ f g => .inr (am_rev (agree _ _ f g))) hd nd hl hl dl pay charge lv lu))
  have zero : ∀ (H : X → X → Prop) r, (∀ s, H d s → rc_count Q e o s) →
      BACharge Q e o H l d r → SameRow Q r o := by
    intro H r pos entry
    obtain ⟨hr,s,ds,test⟩ := entry
    rcases test with ⟨_,ro⟩|⟨i,t,ls,dr,it⟩
    · exact ro
    have to' := (ro_proper w (roc_nonnegative w (count_mul w hl (pos s ds) ls))
      (roc_nonnegative w (count_mul w hd hr dr)) it).2
    exact ((am_zero w dr).mp to').resolve_left nd
  exact am_trans (zero F u (fun s ds =>
    count_move w ha (data.2.2 d d a s hd nd am_refl da ds)) pay)
    (am_rev (zero G v (fun s ds =>
      count_move w hb (out.2.2 d d b s hd nd am_refl db ds)) charge))

#print axioms bws_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
