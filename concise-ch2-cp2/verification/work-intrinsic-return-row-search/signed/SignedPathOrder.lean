import SignedPathCayley
import ReturnMidCentral
import ReturnOrbitObserve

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

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A phase and its composition with negation recover either the
    direct or reversed order for the same moved pair. -/
theorem hs_path_signed (r : ReturnsAt K e f o)
    (g : CentralMotion K M) (yj : M y j) (vk : M v k)
    (pos : ∃ i l t, M y i ∧ M v l ∧ K x i t ∧ K u l t)
    (neg : ∃ i l t, Chain M (fun a b => IntrinsicSum (Links K) a b o) y i ∧
      Chain M (fun a b => IntrinsicSum (Links K) a b o) v l ∧ K x i t ∧ K u l t) :
    SameProbes (Links K) x j u k ∨ SameProbes (Links K) x j k u := by
  have p := r.spine
  obtain ⟨a,xa,ua⟩ := hs_path_representatives r pos g yj vk
  have n := parallel_central r.source (negate_bridge p) (negate_parallel p)
  have both := (mi_central r).mp (sc_join ((mi_central r).mpr g) ((mi_central r).mpr n))
  obtain ⟨s,js⟩ := (negate_bridge p).left j
  obtain ⟨t,kt⟩ := (negate_bridge p).left k
  obtain ⟨b,xb,ub⟩ := hs_path_representatives (j := s) (k := t) r neg both
    ⟨j,yj,js⟩ ⟨k,vk,kt⟩
  exact nx_joint (nx_partner r) ⟨a,xa,.inl ua⟩ (hs_path_negative r js kt xb ub)

/-- Use a motion and its composite with negation on the same pair.
    When the first moved reading is self-adjoint, the two possible
    orders from the signed comparison give the same ordered answer. -/
theorem hs_path_fixed (r : ReturnsAt K e f o)
    (test : ∀ D, CentralMotion K D →
      ∃ i l t, D y i ∧ D v l ∧ K x i t ∧ K u l t)
    (g : CentralMotion K M) (yj : M y j) (vk : M v k)
    (xj : Projective.pairing (Links K) e x j d)
    (jx : Projective.pairing (Links K) e j x d) :
    SameProbes (Links K) x j u k := by
  have p := r.spine
  have n := parallel_central r.source (negate_bridge p) (negate_parallel p)
  have both := (mi_central r).mp (sc_join ((mi_central r).mpr g) ((mi_central r).mpr n))
  rcases hs_path_signed (x := x) (u := u) r g yj vk (test _ g) (test _ both) with direct|back
  · exact direct
  have flip := ro_sign_flip p back
  have self := (probe_equal p xj jx).mpr rfl
  exact fun D dil => (self D dil).trans (flip D dil)

/-- For each reference pair choose the two motions before the
    candidate pair. The four tests use the original table alone.
    No thermal response, square root or global path condition is used. -/
theorem hs_path_four (r : ReturnsAt K e f o) (x y : X) :
    ∃ N M, CentralMotion K N ∧ CentralMotion K M ∧ CentralMotion K (Chain M N) ∧
      ∀ u v, (∀ D : X → X → Prop, D=Eq ∨ D=N ∨ D=M ∨ D=Chain M N →
        ∃ i l t, D y i ∧ D v l ∧ K x i t ∧ K u l t) ↔ SameProbes (Links K) x y u v := by
  have p := r.spine
  obtain ⟨a,_,yx,_⟩ := pair_value p y x
  obtain ⟨b,_,xy,_⟩ := pair_value p x y
  obtain ⟨c,unit,detect⟩ := hs_path_cayley p (pair_hermitian p yx xy)
  have g := ordered_central_scale r unit
  have n := parallel_central r.source (negate_bridge p) (negate_parallel p)
  have both := (mi_central r).mp (sc_join ((mi_central r).mpr g) ((mi_central r).mpr n))
  refine ⟨_,_,n,g,both,?_⟩
  intro u v
  constructor
  · intro test
    obtain ⟨s,t,z,ys,vt,xs,ut⟩ := test _ (.inr (.inl rfl))
    obtain ⟨i,l,w,yi,vl,xw,uw⟩ := test Eq (.inl rfl)
    subst i
    subst l
    rcases nx_joint (nx_partner r) (show nx_echo K x y u v from ⟨w,xw,.inl uw⟩)
        (hs_path_negative r ys vt xs ut) with direct|old
    · exact direct
    obtain ⟨j,yj⟩ := g.1.1 y
    obtain ⟨k,vk⟩ := g.1.1 v
    rcases hs_path_signed (x := x) (u := u) r g yj vk (test _ (.inr (.inr (.inl rfl))))
        (test _ (.inr (.inr (.inr rfl)))) with direct|moved
    · have back := (mi_central r).mp (ro_inverse ((mi_central r).mpr g))
      exact hs_path_move (j := y) (k := v) r direct back yj vk
    have eq := hs_path_twice p (Release.geometry r).2.2.1 yx xy unit detect yj vk old moved
    have self := (probe_equal p xy yx).mpr eq.symm
    have flip := ro_sign_flip p old
    exact fun D dil => (self D dil).trans (flip D dil)
  intro same D allowed
  apply hs_path_read r same D
  rcases allowed with h|h|h|h
  · exact h.symm ▸ central_identity K
  · exact h.symm ▸ n
  · exact h.symm ▸ g
  exact h.symm ▸ both

/-- All central readings recover the order of any comparison in a
    marked return. No global closure is needed, even at the poles. -/
theorem hs_path_exact (r : ReturnsAt K e f o) :
    (∀ D, CentralMotion K D → ∃ i l t, D y i ∧ D v l ∧ K x i t ∧ K u l t) ↔
      SameProbes (Links K) x y u v := by
  refine ⟨?_,hs_path_read r⟩
  intro test
  obtain ⟨N,M,n,g,both,four⟩ := hs_path_four r x y
  apply (four u v).mp
  intro D allowed
  apply test D
  rcases allowed with h|h|h|h
  · exact h.symm ▸ central_identity K
  · exact h.symm ▸ n
  · exact h.symm ▸ g
  exact h.symm ▸ both

#print axioms hs_path_signed
#print axioms hs_path_fixed
#print axioms hs_path_four
#print axioms hs_path_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
