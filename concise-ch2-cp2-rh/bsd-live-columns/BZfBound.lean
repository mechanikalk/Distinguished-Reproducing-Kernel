import BZfStep
import BZfWalk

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

/-- If all the first i+2 strides fit m, the change after deletion
    fits 2^i times (m + pm + pm), even when some strides are zero. -/
def BZfBound (Q : X → X → Prop) (e o i p m z : X) : Prop :=
  ∃ v r a b c l, IntrinsicSum Q e e v ∧ rpow_at Q e o v i r ∧
    am_mul Q e o p m a ∧ IntrinsicSum Q a a b ∧ IntrinsicSum Q m b c ∧
    am_mul Q e o r c l ∧ Box Q e o z l

theorem bzf_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v) (pv : am_mul Q e o p v u)
    (miss : ¬ CountDvd Q e o p v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (left : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x)
    (right : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n t)
    (tz : IntrinsicSum Q t z x) (hm : rc_count Q e o m) (il : IntrinsicSum Q i e l)
    (cap : ∀ d H y, BZfStride Q e o p (BFsKeep Q o (BFsInside Q e o u) G) d H →
      Within Q e o d l → BKAt Q e o H n p y → Box Q e o y m) :
    BZfBound Q e o i p m z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have hu := count_mul w hp.1 hv pv
  have pu : CountDvd Q e o p u := ⟨v,hv,pv⟩
  have src := bfs_keep w data (bfs_inside w hu)
  have add := (an_group w).reversible.toProbeSum.total
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨q,ee⟩ := add e e
  have hq := rc_succ (count_one w) ee
  obtain ⟨a,ha,pm⟩ := cd_mul w hp.1 hm
  obtain ⟨b,aa⟩ := add a a
  obtain ⟨c,mb⟩ := add m b
  have hc := count_add w hm (count_add w ha ha aa) mb
  let T := fun (d : X) (V : X → X → Prop) =>
    ∃ r y, rpow_at Q e o q d r ∧ am_mul Q e o r c y ∧
      ∀ j, rc_count Q e o j → IntrinsicSum Q d j i → BZfGap Q e o n p j x y V
  have all : T i (BFsKeep Q o (BFsInside Q e o u) (BSpCut Q e o p G)) := by
    refine bzf_walk w hA hB mask path hp hu pu T ?_ ?_
    · intro d V do' out init
      refine ⟨e,c,(rpow_zero_iff w (cd_axis w hq) do').mpr am_refl,am_one_left,?_⟩
      intro j hj dj
      have ji := (rc_add_zero w do').mp (an_swap w dj)
      exact bzf_gap w src out hp hn nn hm pm aa mb hj
        ((ag_rows w ji am_refl am_refl).mpr il) init left cap
    rintro d k V W _ dk before after diff ⟨r,y,qr,rc,ih⟩
    have hr := bmo_count w hq qr
    obtain ⟨s,_,qs⟩ := cd_mul w hq hr
    obtain ⟨g,_,qy⟩ := cd_mul w hq (count_mul w hr hc rc)
    refine ⟨s,g,rpow_succ qr dk qs,am_compose w qs rc qy,?_⟩
    intro j hj kj
    obtain ⟨f',jf⟩ := add j e
    exact bzf_step w before after hp hn nn diff ((ri_double w ee).mp qy) hj jf
      (ih _ (rc_succ hj jf) (az_rotate w dk (an_swap w jf) kj))
  obtain ⟨r,y,qr,rc,final⟩ := all
  have out := bfs_keep w (bsp_cut_data w data hp) (bfs_inside w hu)
  have back := bfs_step w data hp hv pv miss
  have read := bdr_total w out (fun i a b hi ni ia ib => am_rev (back i b a hi ni ib ia)) right
  obtain ⟨g,tg,gy⟩ := (final o (rc_null am_refl) (zero i).2).1 t read
  exact ⟨q,r,a,b,c,y,ee,qr,pm,aa,mb,rc,bo_box w ((an_group w).cancel tg tz am_refl) gy⟩

#print axioms BZfBound
#print axioms bzf_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
