import SignedHeatAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {I : Type} {W : I → X → Prop}

/-- A successful test of two old entries at the mark can be read on a
    reversed pair at that mark in some larger stage. The new row is
    distinct from every old row. Different tests can use different stages. -/
def hs_revisit (K : X → X → X → Prop) (e : X) (W : I → X → Prop) :=
  ∀ i x s t, W i e → W i x → K x e s → K e e t →
    ∀ D, Dilation (Links K) D → ProbeHit (Links K) D s t →
      ∃ j z u v, (∀ w, W i w → W j w) ∧ W j z ∧ W j u ∧ W j v ∧
        (∀ w, W i w → ¬ SameRow (Links K) z w) ∧
        K z e u ∧ K e z v ∧ ProbeHit (Links K) D u v

/-- Necessity only needs the family to see each two-point input.
    The output stage, freshness and retention can all be forgotten. -/
theorem hs_revisit_full (r : ReturnsAt K e f o)
    (seen : ∀ x, ∃ i, W i e ∧ W i x) (test : hs_revisit K e W) : cl_full K := by
  rintro D dil ⟨a,b,c,d,s,t,ab,cd,hit⟩
  obtain ⟨x,u,v,xe,ee,same⟩ := cl_reduce r r.spine.unit ab cd
  obtain ⟨i,ie,ix⟩ := seen x
  obtain ⟨j,z,l,m,_,_,_,_,_,ze,ez,ok⟩ :=
    test i x u v ie ix xe ee D dil ((same D dil).mp hit)
  exact ⟨z,e,l,m,ze,ez,ok⟩

/-- The converse can put the new representative outside even the
    one-step outputs and carry all those outputs to the later stage. -/
theorem hs_revisit_fresh (r : ReturnsAt K e f o) (full : cl_full K)
    (fin : ∀ i, Batch (W i))
    (cover : ∀ S : X → Prop, Batch S → ∃ j, ∀ w, S w → W j w)
    (i : I) (xe : K x e s) (ee : K e e t) :
    ∃ j z u v, (∀ w, Growth.Step K (W i) w → W j w) ∧ W j z ∧ W j u ∧ W j v ∧
      (∀ w, Growth.Step K (W i) w → ¬ SameRow (Links K) z w) ∧
      K z e u ∧ K e z v ∧ SameProbes (Links K) s t u v := by
  have fs := Release.finite_next r (fin i)
  obtain ⟨z,u,v,ze,ez,same,fresh⟩ := cl_close r full r.spine.unit xe ee fs
  obtain ⟨j,all⟩ := cover _ (Release.insert v (Release.insert u (Release.insert z fs)))
  exact ⟨j,z,u,v,fun w h => all w (.inl (.inl (.inl h))),
    all z (.inl (.inl (.inr rfl))),all u (.inl (.inr rfl)),all v (.inr rfl),
    fresh,ze,ez,same⟩

/-- Any family of finite stages covering every finite request works.
    No enumeration or choice of a global witness function is needed. -/
theorem hs_revisit_iff (r : ReturnsAt K e f o)
    (fin : ∀ i, Batch (W i))
    (cover : ∀ S : X → Prop, Batch S → ∃ j, ∀ w, S w → W j w) :
    hs_revisit K e W ↔ hs_axis_closure (Links K) e := by
  apply Iff.trans _ (hs_heat_full r).symm
  constructor
  · intro test
    refine hs_revisit_full r ?_ test
    intro x
    obtain ⟨i,all⟩ := cover _ (Release.insert x (Release.single e))
    exact ⟨i,all e (.inl rfl),all x (.inr rfl)⟩
  intro full i x s t _ _ xe ee D dil hit
  obtain ⟨j,z,u,v,old,jz,ju,jv,fresh,ze,ez,same⟩ :=
    hs_revisit_fresh r full fin cover i xe ee
  exact ⟨j,z,u,v,fun w h => old w (.inl h),jz,ju,jv,
    fun w h => fresh w (.inl h),ze,ez,(same D dil).mp hit⟩

/-- All finite states form a canonical family even on an uncountable carrier. -/
theorem hs_all_stages (r : ReturnsAt K e f o) :
    hs_revisit K e (fun i : {S : X → Prop // Batch S} => i.val) ↔
      hs_axis_closure (Links K) e :=
  hs_revisit_iff (W := fun i : {S : X → Prop // Batch S} => i.val) r
    (fun i => i.property) (fun S fs => ⟨⟨S,fs⟩,fun _ h => h⟩)

#print axioms hs_revisit
#print axioms hs_revisit_full
#print axioms hs_revisit_fresh
#print axioms hs_revisit_iff
#print axioms hs_all_stages
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
