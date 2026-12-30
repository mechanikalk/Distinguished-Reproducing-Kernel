import BRvBound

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

/-- A sufficiently late cut leaves a tail passing the fixed test eventually.
    Its endpoint threshold may depend on the cut. -/
def BRvStable (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ ∀ r R, rc_count Q e o r → Within Q e o b r →
      BOData Q e o R → BRvTail Q e o G r R → BRvBound Q e o (BODiv Q e o R) m

theorem brv_stable_of_uniform (_w : rw_marked Q e o f M D P)
    (uniform : BRvUniform Q e o G) : BRvStable Q e o G := by
  intro m hm nm
  obtain ⟨b,hb,all⟩ := uniform m hm nm
  exact ⟨b,hb,fun r R hr br rest tail =>
    ⟨o,rc_null am_refl,fun n v x s hn _ _ => all r R hr br rest tail n v x s hn⟩⟩

theorem brv_stable (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (zero : BCnZero Q e o G) :
    BOThin Q e o (BODiv Q e o G) ↔ BRvStable Q e o G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have src := bo_repeat_data w data
  constructor
  · intro next m hm nm
    obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
    have nj := aq_live w pm (ri_two_live w two) nm
    obtain ⟨b,hb,all⟩ := brv_front w data zero hj nj
    refine ⟨b,hb,?_⟩
    intro r R hr br rest tail
    obtain ⟨H,out,cut⟩ := brv_cut w data hr
    exact brv_bound w (bo_repeat_data w out) src (bo_repeat_data w rest)
      (fun _ _ _ _ left right mid => .inr (brv_pair w data out rest hr cut tail left mid right))
      two hm pm (all r H hr br out cut) (next j hj nj)
  intro stable m hm nm
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  have nj := aq_live w pm (ri_two_live w two) nm
  obtain ⟨b,hb,all⟩ := brv_front w data zero hj nj
  obtain ⟨d,hd,late⟩ := stable j hj nj
  obtain ⟨r,hr,after⟩ := bb_middle_after w hb hd
  obtain ⟨br,dr,_⟩ := after r (bo_inside w)
  obtain ⟨H,out,cut⟩ := brv_cut w data hr
  obtain ⟨R,rest,tail⟩ := brv_tail w data hr
  exact brv_bound w (bo_repeat_data w out) (bo_repeat_data w rest) src
    (fun _ _ _ _ left mid right => .inl (brv_pair w data out rest hr cut tail left mid right))
    two hm pm (all r H hr br out cut) (late r R hr dr rest tail)

/-- Exact condition for the next pass whenever the present layer fades. -/
theorem brv_adjacent (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G) :
    BOThin Q e o (BODiv Q e o G) ↔ BCnZero Q e o G ∧ BRvStable Q e o G :=
  ⟨fun next =>
    ⟨bcn_adjacent w data thin next,(brv_stable w data (bcn_adjacent w data thin next)).mp next⟩,
    fun pair => (brv_stable w data pair.1).mpr pair.2⟩

#print axioms BRvStable
#print axioms brv_stable_of_uniform
#print axioms brv_stable
#print axioms brv_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
