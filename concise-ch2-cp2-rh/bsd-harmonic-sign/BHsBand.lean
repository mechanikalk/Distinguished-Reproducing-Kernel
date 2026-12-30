import BHsPrefix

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

/-- All strictly earlier readings under one cutoff, including all
    representatives and all decompositions of the given depth. -/
def BHsBand (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k m N : X) : Prop :=
  ∀ i j G, BORepeat Q e o F i G → rc_count Q e o j → ¬ SameRow Q j o →
    IntrinsicSum Q i j k → BHsPrefix Q e o G j m N

theorem bhs_join (w : rw_marked Q e o f M D P)
    (ab : IntrinsicSum Q a e b)
    (head : BHsPrefix Q e o F b m N) (tail : BHsBand Q e o (BODiv Q e o F) a m N) :
    BHsBand Q e o F b m N := by
  intro i j G path hj nj ij
  refine bo_last path (fun t H => IntrinsicSum Q t j b → BHsPrefix Q e o H j m N) ?_ ?_ ij
  · exact fun _ io sum => bhs_move w ((rc_add_zero w io).mp (an_swap w sum)) head
  intro r s H short rs sj
  have step : BORepeat Q e o (BODiv Q e o F) r (BODiv Q e o H) :=
    short (fun l R => BORepeat Q e o (BODiv Q e o F) l (BODiv Q e o R))
      (fun _ lo => bo_begin lo) (fun _ _ _ prev next => bo_more prev next)
  obtain ⟨z,jr⟩ := (an_group w).reversible.toProbeSum.total j r
  have za := rc_injective w ((rc_add_step w rs jr).mp (an_swap w sj)) ab am_refl
  exact tail r j _ step hj nj ((ag_rows w am_refl am_refl za).mp (an_swap w jr))

theorem bhs_band (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (fade : BOFades Q e o F k)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧ ∀ N, rc_count Q e o N → Within Q e o b N →
      BHsBand Q e o F k m N := by
  refine rc_induct hk (fun t => ∀ H, BOData Q e o H → BOFades Q e o H t →
    ∃ b, rc_count Q e o b ∧ ∀ N, rc_count Q e o N → Within Q e o b N →
      BHsBand Q e o H t m N) ?_ ?_ F data fade
  · intro t to' H src _
    refine ⟨o,rc_null am_refl,?_⟩
    intro _ _ _ i j G path hj nj ij
    have hi := (bo_layer w src path).1
    exact (nj (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl to').mp ij)).2).elim
  intro a b ha ih ab H src endpt
  have one := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have step : BORepeat Q e o H e (BODiv Q e o H) := bo_more (bo_begin am_refl) one
  have rest := (bsp_split w src step ha (an_swap w ab)).mp endpt
  obtain ⟨c,hc,head⟩ := bhs_prefix w src (rc_succ ha ab) (roc_live w ha ab) endpt hm nm
  obtain ⟨d,hd,tail⟩ := ih _ (bo_repeat_data w src) rest
  obtain ⟨p,hp,both⟩ := bb_middle_after w hc hd
  refine ⟨p,hp,?_⟩
  intro N hN pN
  obtain ⟨cN,dN,_⟩ := both N pN
  exact bhs_join w ab (head N hN cN) (tail N hN dN)

#print axioms BHsBand
#print axioms bhs_join
#print axioms bhs_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
