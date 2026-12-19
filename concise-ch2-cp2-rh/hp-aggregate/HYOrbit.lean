import HYTerms

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b h : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {S : X → Prop}
variable {N U V Y Z : (X × (α → X)) × (X × (α → X))}

/-- Compare the same two observers against every retained mode at
    the specified values. -/
def HYTests (Q : X → X → Prop) (e o : X) {α : Type} (F : (α → X → Prop) → X → Prop)
    (R : (α → X) → (α → X) → Prop) (N : (X × (α → X)) × (X × (α → X)))
    (S : X → Prop) (a : X) (U V : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∀ h, S h → ∀ Y Z, HMEigen Q e o F R (HMCore Q e o F R N) h Y Z → HMRead Q e o F a U V Y

/-- Moving the observer multiplies its reading by the same real
    eigenvalue when the mode is in the second slot. -/
theorem hy_signal (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ev : HMEigen Q e o F R (HMCore Q e o F R N) h Y Z)
    (uv : HOAction Q e o F R U V)
    (uy : HTPair Q e o F U Y a) (vy : HTPair Q e o F V Y b) : am_mul Q e o h a b := by
  have full := hm_full w idx ev
  have real := (hk_full w idx full).2.2
  have ry := ho_valid full.1.1
  obtain ⟨_,yu⟩ := ht_pair_total w idx ry (ho_valid uv.1)
  obtain ⟨_,yv⟩ := ht_pair_total w idx ry (ho_valid uv.2.1)
  obtain ⟨_,ha,_⟩ := am_total w (am_star_axis w real) a
  have star := ac_star_product w real (ht_pair_star w idx yu uy) (hm_signal w idx full uv yu yv) ha
  exact am_move w ha am_refl am_refl (am_star_congr w star (ht_pair_star w idx yv vy) am_refl)

/-- A comparison forced at the initial observation propagates along
    its orbit and hence to every determined test. -/
theorem hy_orbit (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (start : ∀ a U V, HOSpace Q e o F R U → HOSpace Q e o F R V → Aligned Q e a →
      HYTests Q e o F R N S a U V → HMRead Q e o F a U V N)
    (ru : HOSpace Q e o F R U) (rv : HOSpace Q e o F R V) (ra : Aligned Q e a)
    (tests : HYTests Q e o F R N S a U V) (core : HMCore Q e o F R N Y) :
    HMRead Q e o F a U V Y := by
  refine core.2 a U V ru rv ?_
  intro W orbit
  refine orbit (fun T => ∀ B C, HOSpace Q e o F R B → HOSpace Q e o F R C →
    HYTests Q e o F R N S a B C → HMRead Q e o F a B C T)
    (fun B C rb rc => start a B C rb rc ra) ?_ U V ru rv tests
  intro T D₀ ih step B C rb rc prev
  obtain ⟨B',bb⟩ := total B rb
  obtain ⟨C',cc⟩ := total C rc
  apply (hm_shift w idx bb cc step).mp
  refine ih B' C' bb.2.1 cc.2.1 ?_
  intro h sh L M' ev x y bx cy
  have rl := ho_valid ev.1.1.1
  obtain ⟨_,bl⟩ := ht_pair_total w idx (ho_valid rb) rl
  obtain ⟨_,cl⟩ := ht_pair_total w idx (ho_valid rc) rl
  exact packet_commute w (hy_signal w idx ev bb bl bx)
    (prev h sh L M' ev _ _ bl cl) (hy_signal w idx ev cc cl cy)

#print axioms HYTests
#print axioms hy_signal
#print axioms hy_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
