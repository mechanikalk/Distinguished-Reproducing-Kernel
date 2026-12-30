import BZfMaximum
import BZfBound
import BZfRead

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

theorem bzf_nonzero (w : rw_marked Q e o f M D P) (price : BZfBound Q e o i p m z)
    (nz : ¬ SameRow Q z o) : ¬ SameRow Q m o := by
  rintro mo
  obtain ⟨_,_,_,_,_,_,_,_,pm,aa,mb,rc,q,hq,⟨s,hs,qs⟩,side⟩ := price
  have ao := (am_zero w pm).mpr (.inr mo)
  have bo' := am_trans (am_rev ((rc_add_zero w ao).mp aa)) ao
  have co := am_trans (am_rev ((rc_add_zero w bo').mp mb)) mo
  have lo := (am_zero w rc).mpr (.inr co)
  have qo := (ro_proper w (roc_nonnegative w hq) (roc_nonnegative w hs)
    ((ag_rows w am_refl am_refl lo).mp qs)).1
  exact nz (side.elim (fun eq => am_trans eq qo)
    (fun neg => (rc_add_zero w qo).mp (an_swap w neg)))

/-- One maximum, fixed before the marked list. Its own signed value
    detects the count, and the deletion is bounded in terms of it. -/
def BZfPeak (Q : X → X → Prop) (e o A B i n p u z : X) (G : X → X → Prop) : Prop :=
  ∃ l d H y m, IntrinsicSum Q i e l ∧
    BZfStride Q e o p (BFsKeep Q o (BFsInside Q e o u) G) d H ∧
    Within Q e o d l ∧ BKAt Q e o H n p y ∧ ¬ SameRow Q y o ∧
    rc_count Q e o m ∧ (SameRow Q y m ∨ IntrinsicSum Q y m o) ∧
    (∀ b W a, BZfStride Q e o p (BFsKeep Q o (BFsInside Q e o u) G) b W →
      Within Q e o b l → BKAt Q e o W n p a → Box Q e o a m) ∧
    BZfBound Q e o i p m z ∧
    ∀ F, (BZfRead Q e o A B p i n u F G ↔ BYyHit Q e o A B p i F G) ∧
      (BZfHit Q e o A B p i F H n ↔ BYyHit Q e o A B p i F G)

theorem bzf_detect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (pv : am_mul Q e o p v u)
    (miss : ¬ CountDvd Q e o p v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (left : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x)
    (right : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n t)
    (tz : IntrinsicSum Q t z x) (nz : ¬ SameRow Q z o) :
    BZfPeak Q e o A B i n p u z G := by
  obtain ⟨hi,data⟩ := bo_layer w (bu_reading w hA hB mask).1 path
  have hu := count_mul w hp.1 hv pv
  have src := bfs_keep w data (bfs_inside w hu)
  obtain ⟨l,il⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨d,H,y,m,run,dl,obs,hm,mag,cap⟩ :=
    bzf_maximum w src hp hn nn (rc_succ hi il)
  have bound := bzf_bound w hA hB mask path hp hv pv miss hn nn left right tz hm il cap
  have nm := bzf_nonzero w bound nz
  have ny : ¬ SameRow Q y o := fun yo => nm (mag.elim
    (fun eq => am_trans (am_rev eq) yo) (fun neg => (rc_add_zero w yo).mp (an_swap w neg)))
  have live : BZfLive Q e o n p i (BFsKeep Q o (BFsInside Q e o u) G) :=
    ⟨d,H,y,l,il,run,dl,obs,ny⟩
  refine ⟨l,d,H,y,m,il,run,dl,obs,ny,hm,mag,cap,bound,?_⟩
  intro F
  have test := bzf_read (F:=F) w hA hB mask path hn nn hu hp live
  refine ⟨test,fun hit => test.mp ⟨d,H,y,l,il,run,dl,obs,ny,hit⟩,?_⟩
  intro pass
  have hit := pass
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,base,_⟩,⟨_,_,_,_,_,_,_,marked,_⟩,_⟩ := pass
  have unit := bk_unit w (bu_start am_refl am_refl) path
  exact bzf_of_count w (bzf_layer w src hp run).2 hn nn hp hi base marked
    ((byy_local w data unit hp hi base marked).mp hit)

#print axioms bzf_nonzero
#print axioms BZfPeak
#print axioms bzf_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
