import HWMeasure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V Y Z N B C : (X × (α → X)) × (X × (α → X))}

variable {φ ρ : α → X} {ν : α}

/-- The midpoint sees the same reading with a blank second slot
    and with the lifted response slot. -/
theorem hw_probe (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (probe : HMProbe Q e o I F R ν N) (rk : Aligned Q e k)
    (rx : Aligned Q e x) (atν : SameRow Q (φ ν) x) :
    HTPair Q e o F ((e,φ),(k,ρ)) N x := by
  have ru : HTValid Q e ((e,φ),(k,ρ)) := ⟨am_unit,rk⟩
  obtain ⟨a,un⟩ := ht_pair_total w idx ru (ho_valid probe.1)
  have reading := probe.2.1 _ x a ru
    (am_move w am_one_left am_refl am_refl atν) un
  exact hw_rows w un (ap_unique w reading (ap_scalar w rx))

/-- The residual is the recovered square between N and its component
    along the first slot alone. -/
def HWFirst (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (N U : (X × (α → X)) × (X × (α → X))) (s : X) : Prop :=
  ro_positive Q e o s ∧ ∃ B g, HWPart Q e o F N U B ∧ HTPair Q e o F B B s ∧
    HTPair Q e o F B N s ∧ IntrinsicSum Q s g e ∧ ro_real_square Q e o g ∧
    (SameRow Q g o ↔ HKSame Q e o I B N) ∧
    (SameRow Q s e ↔ HKSame Q e o I B N) ∧
    (∀ C, HWPart Q e o F N U C → HKSame Q e o I C B) ∧
    ∀ y, HWWeight Q e o F N U y ↔ SameRow Q y s

theorem hw_first (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (probe : HMProbe Q e o I F R ν N)
    (rx : Aligned Q e x) (atν : SameRow Q (φ ν) x) (nx : ¬ SameRow Q x o)
    (mass : HRPair Q e o F φ φ m) (pos : ro_positive Q e o m)
    (rt : Aligned Q e t) (nt : ¬ SameRow Q t o) (tx : ap_value Q e o t x m) :
    ∃ s, HWFirst Q e o I F N ((e,φ),(o,ρ)) s ∧ am_mul Q e o t s x := by
  let D := ((e,φ),(o,ρ))
  have rn := ho_valid probe.1
  have ru : HTValid Q e D := ⟨am_unit,am_null w⟩
  have dn := hw_probe (ρ:=ρ) w idx probe (am_null w) rx atν
  have dd : HTPair Q e o F D D m := (ht_pad (A:=(o,ρ)) w idx ru am_refl (am_null w)).1 _
    m (ht_unit_read (φ:=φ) (ψ:=φ) mass w am_one_left)
  obtain ⟨B,s,part,bb,bn,ps,unique⟩ := hw_measure w idx rn ru dn nx dd pos.2
  obtain ⟨g,sg,pg,zero⟩ := hw_gap w idx probe.2.2.1 bn bb
  have law : ∀ u, HWWeight Q e o F N D u → am_mul Q e o t u x :=
    fun _ => hw_rule w idx rn ru dn nx dd rt tx
  have ts := law s ⟨B,part,bb⟩
  have test : SameRow Q s e ↔ HKSame Q e o I B N := by
    refine ⟨fun se => zero.mp ?_,fun same => (rc_add_zero w (zero.mpr same)).mp sg⟩
    exact (an_group w).cancel sg ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).2
      (am_rev se)
  refine ⟨s,⟨ps,B,g,part,bb,bn,sg,pg,zero,test,unique,?_⟩,ts⟩
  intro y
  exact ⟨fun value => (am_cancel w nt (law _ value) ts).mpr am_refl,
    fun ys => ⟨B,part,hw_rows w bb (am_rev ys)⟩⟩

#print axioms hw_probe
#print axioms HWFirst
#print axioms hw_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
