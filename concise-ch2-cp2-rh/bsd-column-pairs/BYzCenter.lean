import BYzTrace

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Multiply the complete scan by a fixed prime, preserving its
    original endpoint and its signed entries. -/
theorem byz_center_scale (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (data : BYzData Q e o F)
    (one : BYzSum Q e o p F a)
    (many : BYzSum Q e o p (BYzProd Q e o (fun _ x => SameRow Q x p) F) b) :
    am_mul Q e o p a b := by
  refine byz_scale w (.inl hp.1) (byz_product w (byz_const w (.inl hp.1)) data)
    ?_ one many
  rintro i x _ hi ix ⟨u,v,up,iv,uv⟩
  exact am_move w uv up (data.2.2 i i v x hi am_refl iv ix) am_refl

/-- Summing C + E = p over the constants gives zero for the signed
    trace E. Both product identities then use the same mixed scan. -/
theorem byz_center (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hA : Whole Q e o A)
    (sq : am_mul Q e o p p m) (cube : am_mul Q e o p m l)
    (total : BYzSum Q e o p (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c) m)
    (raw : BYzSum Q e o p (BYzProd Q e o
      (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c)
      (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c)) a) :
    BYzSum Q e o p (BYzTrace Q e o A p) o ∧
      ∃ s, BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o A p) (BYzTrace Q e o A p)) s ∧
        IntrinsicSum Q s l a := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have curve := byz_curve w hp hA
  have trace := byz_trace w hp hA
  have fixed := byz_const w (.inl hp.1)
  have pair : ∀ B c s, rc_count Q e o B → BYzSum Q e o p (BYzCol Q e o A p B) c →
      BYzTrace Q e o A p B s → IntrinsicSum Q c s p := by
    rintro B c s hB left ⟨d,right,ds⟩
    exact (ag_rows w (curve.2.2 B B d c hB am_refl right left) am_refl am_refl).mp ds
  have mean : BYzSum Q e o p (BYzTrace Q e o A p) o := by
    obtain ⟨u,signed⟩ := byz_exist w trace hp.1
    obtain ⟨v,konst⟩ := byz_exist w fixed hp.1
    have vm := am_congr w (byz_constant w (.inl hp.1) hp.1 konst) sq am_refl am_refl
    have mu := byz_add w trace fixed (fun B c s _ hB read hit vp =>
      (ag_rows w am_refl am_refl (am_rev vp)).mp (pair B c s hB read hit)) total signed konst
    exact ba_fold_move w signed (grp.cancel mu (zero m).2 vm)
  have mixed := byz_product w curve trace
  have square := byz_product w trace trace
  obtain ⟨b,join⟩ := byz_exist w mixed hp.1
  obtain ⟨s,energy⟩ := byz_exist w square hp.1
  have ab : IntrinsicSum Q a b l := by
    have many := byz_product w fixed curve
    obtain ⟨d,scaled⟩ := byz_exist w many hp.1
    have dl := am_congr w (byz_center_scale w hp curve total scaled) cube am_refl am_refl
    refine (ag_rows w am_refl am_refl dl).mp (byz_add w mixed many ?_ raw join scaled)
    rintro B _ _ _ hB ⟨x,y,bx,by',xy⟩ ⟨z,t,bz,bt,zt⟩ ⟨u,v,up,bv,uv⟩
    have zx := curve.2.2 B B z x hB am_refl bz bx
    have vx := curve.2.2 B B v x hB am_refl bv bx
    exact ag_distrib w (pair B y t hB by' bt) xy (am_move w zt zx am_refl am_refl)
      (aq_comm w (am_move w uv up vx am_refl) (ad_axis w xy))
  have bs : IntrinsicSum Q b s o := by
    have many := byz_product w fixed trace
    obtain ⟨d,scaled⟩ := byz_exist w many hp.1
    have do' := (am_zero w (byz_center_scale w hp trace mean scaled)).mpr (.inr am_refl)
    refine (ag_rows w am_refl am_refl do').mp (byz_add w square many ?_ join energy scaled)
    rintro B _ _ _ hB ⟨x,y,bx,by',xy⟩ ⟨z,t,bz,bt,zt⟩ ⟨u,v,up,bv,uv⟩
    have ty := trace.2.2 B B t y hB am_refl bt by'
    have vy := trace.2.2 B B v y hB am_refl bv by'
    exact ad_right w grp (pair B x z hB bx bz) xy (am_move w zt am_refl ty am_refl)
      (am_move w uv up vy am_refl)
  exact ⟨mean,s,energy,an_swap w (defect_assoc w ab bs (zero a).2)⟩

#print axioms byz_center_scale
#print axioms byz_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
