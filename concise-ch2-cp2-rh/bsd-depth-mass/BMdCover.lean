import BMdUpper
import BMdLower
import BMdDown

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

/-- Apply descent at l=2(i²+1). The local comparison is then
    U ≤ 2V. Transfer both sides back to the original readings. -/
theorem bmd_cover (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ii : am_mul Q e o i i J) (jd : IntrinsicSum Q J e d) (dl : IntrinsicSum Q d d l)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (div : CountDvd Q e o h t)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p l → CountDvd Q e o p t)
    (dstData : BOData Q e o H)
    (retain : ∀ n x, BSpAvoid Q e o t n → G n x → H n x)
    (ts : IntrinsicSum Q t e s) (ss : IntrinsicSum Q s s N) :
    BMagCover Q e o N (BSmSize Q e o H) := by
  intro x a m b r u v hx nx Nx aa hb all Nb src dst
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have hd := rc_succ (count_mul w hi hi ii) jd
  have hl := count_add w hd hd dl
  have hs := rc_succ ht ts
  have ns := roc_live w ht ts
  have hN := count_add w hs hs ss
  have ha := count_mul w hN hx Nx
  have hm := count_mul w ha ha aa
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have nl := aq_live w ((ri_double w two).mpr dl) np
    (roc_live w (count_mul w hi hi ii) jd)
  have ps := (ri_double w two).mpr ss
  obtain ⟨g,hg,sx⟩ := cd_mul w hs hx
  have ga := be_mono w hx ⟨s,hs,ss⟩ (aq_comm w sx (cd_axis w hx)) (aq_comm w Nx (cd_axis w hx))
  have xa := within_trans w (be_mono w hx (be_pos w hs ns) (am_one_right w (cd_axis w hx))
    (aq_comm w sx (cd_axis w hx))) ga
  obtain ⟨c,hc,sb⟩ := cd_mul w hs hb
  have pc := bhc_assoc w ps sb Nb
  have ac : BACovers Q e o a b := fun _ hi ni ia =>
    all _ hi ni (within_trans w ia (count_square_bound w ha aa))
  have mc := (bmag_clears w hs sb all (bo_inside w)).2
  obtain ⟨u',up⟩ := bo_exists w
    (bnp_part w (bsp_rough_data w (ba_ones w) ht nt) hc) (rc_null am_refl) ha
  obtain ⟨v',vp⟩ := bo_exists w
    (bnp_part w (bsp_rough_data w (bmag_size_data w data) ht nt) hc) (rc_null am_refl) hm
  have uu := bmd_lower w ht nt ts hb ac sb sx ga xa src up
  obtain ⟨z,pv,zv⟩ := bmd_upper w data dstData retain ht nt hc mc two pc vp dst
  obtain ⟨y,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  obtain ⟨i',j',lu,yv,ij⟩ :=
    bmd_down w hA hB mask path ii jd dl hl (bo_inside w) ht nt div cover ha m c u' v' y aa hc mc up vp ll
  have lz := bhc_assoc w (aq_comm w ((ri_double w two).mpr ll) (cd_axis w hl)) pv yv
  have hu := (biv_seen w up (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w vp (fun _ _ _ _ _ => bnp_count w)).1
  exact within_trans w uu (within_trans w (be_order w hl nl hu (count_mul w hp hv pv) lu lz ij) zv)

#print axioms bmd_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
