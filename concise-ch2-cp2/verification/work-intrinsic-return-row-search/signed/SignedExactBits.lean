import SignedExactPowers
import NativeIntrinsicBitsLogic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- On the marked axis, addition, subtraction, multiplication,
    conjugation and each internal counting power have single outputs.
    The subtraction x - y is the solution of y + z = x. -/
theorem hs_exact_scalar_graphs (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ax : Aligned Q e x) (ay : Aligned Q e y) :
    (∃ a, Aligned Q e a ∧ ∀ z, IntrinsicSum Q x y z ↔ z = a) ∧
    (∃ b, Aligned Q e b ∧ ∀ z, IntrinsicSum Q y z x ↔ z = b) ∧
    (∃ c, Aligned Q e c ∧ ∀ z, am_mul Q e o x y z ↔ z = c) ∧
    (∃ d, Aligned Q e d ∧ am_star Q e o d x ∧ ∀ z, am_star Q e o x z ↔ z = d) ∧
    ∀ n, rc_count Q e o n → ∃ t, Aligned Q e t ∧ ∀ z, rpow_at Q e o x n z ↔ z = t := by
  have unique {F : X → Prop} {u : X} (au : Aligned Q e u) (hit : F u)
      (row : ∀ z, F z → SameRow Q z u) (z : X) : F z ↔ z = u := by
    refine ⟨fun h => pin (rw_exact pin au) (row z h),?_⟩
    rintro rfl
    exact hit
  obtain ⟨a,aa,s,sa⟩ := ah_sum w ax ay
  obtain ⟨b,t⟩ := (an_group w).reversible.onto y x
  have ab := az_diff_axis w ay ax t
  obtain ⟨c,m,mc⟩ := am_total w ax y
  have ac := am_closed w m ay
  obtain ⟨d,ad,h,k,hd⟩ := am_star_total w ax
  refine ⟨⟨a,aa,unique aa s sa⟩,⟨b,ab,unique (F := fun z => IntrinsicSum Q y z x)
    ab t (fun _ r => (an_group w).cancel r t am_refl)⟩,⟨c,ac,unique ac m mc⟩,
    ⟨d,ad,k,unique ad h hd⟩,?_⟩
  intro n count
  obtain ⟨z,az,p,pz⟩ := rpow_total w ax count
  exact ⟨z,az,unique az p pz⟩

/-- Both outputs carry a true reading. This uses no choice of a
    representative of a row, and does not require distinct names. -/
theorem hs_exact_verified (s : rax_solution Q e K L) (Z : Prop) :
    (VerifiedBit K Z ↔ Z) ∧ (VerifiedBit L Z ↔ Z) := by
  have verify {F : X → X → X → Prop} (h : AtUnit F e) : VerifiedBit F Z ↔ Z :=
    ⟨fun ⟨_,r,u⟩ => r.2.mpr u,fun z => ⟨e,⟨.inr h,⟨fun _ => h,fun _ => z⟩⟩,h⟩⟩
  obtain ⟨sk,sl⟩ := hs_both_inputs s
  obtain ⟨a,_,_,_,_,r,k,_⟩ := au_criterion.mp (rax_solution_iff.mp sk)
  obtain ⟨b,_,_,_,_,t,_,l⟩ := au_criterion.mp (rax_solution_iff.mp sl)
  exact ⟨verify ⟨a,ra_origin r,(k a a e).mpr (ac_unit r (ap_zero r a)).1⟩,
    verify ⟨b,ra_origin t,(l b b e).mpr (ac_unit t (ap_zero t b)).2⟩⟩

/-- Apply the recording rule to the whole proved statement, including
    any implications, then verify its endpoint on both tables. -/
theorem hs_exact_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rax_solution G E U V → ∀ T, pure_chain U V Z T → VerifiedBit U T ∧ VerifiedBit V T := by
  intro Y G E U V s T chain
  have h := rax_register Z proof Y G E U V s T chain
  have v := hs_exact_verified s T
  exact ⟨v.1.mpr h,v.2.mpr h⟩

/-- The names for false and true are literal points on either
    decoded geometry. Their existence does not decide every proposition. -/
theorem hs_exact_bit_names (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (s : rax_solution Q e K L)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {F : X → X → X → Prop} (face : F = K ∨ F = L) :
    (∀ t, Origin (Links F) t ↔ t = o) ∧ (∀ t, AtUnit F t ↔ t = e) := by
  have side : Equivalent (Links F) (Links K) ∨ Equivalent (Links F) (Links L) := by
    rcases face with rfl|rfl
    · exact .inl (fun _ _ => Iff.rfl)
    exact .inr (fun _ _ => Iff.rfl)
  obtain ⟨⟨_,r⟩,_⟩ := hs_exact_frame_return w k l side
  have p : DistinctAxis (Links F) e := (hs_exact_decode s pin (Links F) side).2.1
  have zero (t : X) : Origin (Links F) t ↔ t = o := by
    refine ⟨fun h => p (rw_exact p (am_null r)) ((am_is_zero r).mp h),?_⟩
    rintro rfl
    exact ra_origin r
  have cell (t : X) : F o o t ↔ t = e := by
    have one := ac_unit w (ap_zero w o)
    rcases face with rfl|rfl
    · refine (k o o t).trans ⟨fun h => pin (.inl rfl) (ac_compact_unique w h one.1),?_⟩
      rintro rfl
      exact one.1
    refine (l o o t).trans ⟨fun h => pin (.inl rfl) (ac_partner_unique w h one.2),?_⟩
    rintro rfl
    exact one.2
  refine ⟨zero,?_⟩
  intro t
  constructor
  · rintro ⟨a,oa,g⟩
    have ao := (zero a).mp oa
    subst a
    exact (cell t).mp g
  exact fun h => ⟨o,ra_origin r,(cell t).mpr h⟩

/-- Arithmetic on represented bits. Negation is the complement to
    the unit. AND is multiplication. OR is x + (1 - x)y. -/
theorem hs_exact_bit_operations (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (zero : ∀ t, Origin (Links K) t ↔ t = o) (one : ∀ t, AtUnit K t ↔ t = e) :
    (∀ Z, (∃ x, ReadsBit K Z x) ↔ Z ∨ ¬ Z) ∧
    ∀ (Z W : Prop) (x y : X), ReadsBit K Z x → ReadsBit K W y →
      ∀ z, (IntrinsicSum Q x z e ↔ ReadsBit K (¬ Z) z) ∧
        (am_mul Q e o x y z ↔ ReadsBit K (Z ∧ W) z) ∧
        ((∃ a b, IntrinsicSum Q x a e ∧ am_mul Q e o a y b ∧ IntrinsicSum Q x b z) ↔
          ReadsBit K (Z ∨ W) z) := by
  have ne : ¬ o = e := by
    intro eq
    subst o
    exact am_one_live w am_refl
  have read {Z : Prop} {x : X} : ReadsBit K Z x ↔ (x = e ∧ Z) ∨ (x = o ∧ ¬ Z) := by
    constructor
    · rintro ⟨r|r,f⟩
      · have xo := (zero x).mp r
        exact .inr ⟨xo,fun z => ne (xo.symm.trans ((one x).mp (f.mp z)))⟩
      exact .inl ⟨(one x).mp r,f.mpr r⟩
    rintro (⟨xe,z⟩|⟨xo,n⟩)
    · exact ⟨.inr ((one x).mpr xe),⟨fun _ => (one x).mpr xe,fun _ => z⟩⟩
    exact ⟨.inl ((zero x).mpr xo),⟨fun z => (n z).elim,
      fun r => (ne (xo.symm.trans ((one x).mp r))).elim⟩⟩
  have yes {Z : Prop} (h : Z) (t : X) : t = e ↔ ReadsBit K Z t :=
    ⟨fun r => read.mpr (.inl ⟨r,h⟩),fun r => (one t).mp (r.2.mp h)⟩
  have no {Z : Prop} (h : ¬ Z) (t : X) : t = o ↔ ReadsBit K Z t := by
    refine ⟨fun r => read.mpr (.inr ⟨r,h⟩),?_⟩
    intro r
    exact ((read.mp r).resolve_left (fun a => h a.2)).1
  have transfer {Z W : Prop} {x : X} (r : ReadsBit K Z x) (eq : W ↔ Z) (z : X) :
      z = x ↔ ReadsBit K W z := by
    rcases read.mp r with ⟨h,t⟩|⟨h,t⟩
    · subst x
      exact yes (eq.mpr t) z
    subst x
    exact no (fun g => t (eq.mp g)) z
  constructor
  · intro Z
    constructor
    · rintro ⟨x,r⟩
      exact (read.mp r).elim (fun a => .inl a.2) (fun a => .inr a.2)
    exact fun h => h.elim (fun p => ⟨e,(yes p e).mp rfl⟩) (fun p => ⟨o,(no p o).mp rfl⟩)
  intro Z W x y zx wy z
  have ay : Aligned Q e y := by
    rcases read.mp wy with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact am_unit
    exact am_null w
  have g := an_group w
  have null := g.reversible.toProbeSum.zero (ra_origin w)
  have add {i j t u : X} (au : Aligned Q e u) (sum : IntrinsicSum Q i j u) :
      IntrinsicSum Q i j t ↔ t = u := by
    refine ⟨fun h => pin (rw_exact pin au) (g.single h sum),?_⟩
    rintro rfl
    exact sum
  have sub {i t u : X} (au : Aligned Q e u) (sum : IntrinsicSum Q i u e) :
      IntrinsicSum Q i t e ↔ t = u := by
    refine ⟨fun h => pin (rw_exact pin au) (g.cancel h sum am_refl),?_⟩
    rintro rfl
    exact sum
  have mul {i t u : X} (au : Aligned Q e u) (m : am_mul Q e o i y u) :
      am_mul Q e o i y t ↔ t = u := by
    refine ⟨fun h => pin (rw_exact pin au) (am_congr w h m am_refl am_refl),?_⟩
    rintro rfl
    exact m
  rcases read.mp zx with ⟨xe,truth⟩|⟨xo,neg⟩
  · subst x
    refine ⟨(sub (am_null w) (null e).2).trans (no (fun n => n truth) z),
      (mul ay am_one_left).trans (transfer wy ⟨fun h => h.2,fun t => ⟨truth,t⟩⟩ z),?_⟩
    refine Iff.trans ?_ (yes (Z := Z ∨ W) (.inl truth) z)
    constructor
    · rintro ⟨a,b,p,q,r⟩
      have ao := (sub (am_null w) (null e).2).mp p
      subst a
      have bo := (mul (am_null w) am_zero_left).mp q
      subst b
      exact (add am_unit (null e).2).mp r
    intro ze
    subst z
    exact ⟨o,o,(null e).2,am_zero_left,(null e).2⟩
  subst x
  refine ⟨(sub am_unit (null e).1).trans (yes neg z),
    (mul (am_null w) am_zero_left).trans (no (fun h => neg h.1) z),?_⟩
  refine Iff.trans ?_ (transfer wy (W := Z ∨ W) ⟨fun t => t.resolve_left neg,Or.inr⟩ z)
  constructor
  · rintro ⟨a,b,p,q,r⟩
    have ae := (sub am_unit (null e).1).mp p
    subst a
    have by' := (mul ay am_one_left).mp q
    subst b
    exact (add ay (null y).1).mp r
  intro zy
  subst z
  exact ⟨e,y,(null e).1,am_one_left,(null y).1⟩

/-- All graphs are intrinsic to the one relation. The very same
    arithmetic evaluates the logical operations on either output. -/
theorem hs_exact_arithmetic (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      (∀ x y, Aligned Q e x → Aligned Q e y →
        (∃ a, Aligned Q e a ∧ ∀ z, IntrinsicSum Q x y z ↔ z = a) ∧
        (∃ b, Aligned Q e b ∧ ∀ z, IntrinsicSum Q y z x ↔ z = b) ∧
        (∃ c, Aligned Q e c ∧ ∀ z, am_mul Q e o x y z ↔ z = c) ∧
        (∃ d, Aligned Q e d ∧ am_star Q e o d x ∧ ∀ z, am_star Q e o x z ↔ z = d) ∧
        ∀ n, rc_count Q e o n → ∃ t, Aligned Q e t ∧ ∀ z, rpow_at Q e o x n z ↔ z = t) ∧
      (∀ a, (Aligned Q e a ∧ ¬ a = o) ↔
        ∃ b, Aligned Q e b ∧ (¬ b = o) ∧
          (∀ t, am_mul Q e o a t e ↔ t = b) ∧ (∀ t, am_mul Q e o t a e ↔ t = b)) ∧
      ∀ F, (F = K ∨ F = L) →
        VerifiedBit F (Concise.ContactInput.datum Q) ∧
        VerifiedBit F (∀ Z, VerifiedBit F Z ↔ Z) ∧
        (∀ Z, (∃ x, ReadsBit F Z x) ↔ Z ∨ ¬ Z) ∧
        ∀ (Z W : Prop) (x y : X), ReadsBit F Z x → ReadsBit F W y →
          ∀ z, (IntrinsicSum Q x z e ↔ ReadsBit F (¬ Z) z) ∧
            (am_mul Q e o x y z ↔ ReadsBit F (Z ∧ W) z) ∧
            ((∃ a b, IntrinsicSum Q x a e ∧ am_mul Q e o a y b ∧ IntrinsicSum Q x b z) ↔
              ReadsBit F (Z ∨ W) z) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,pin,ra_origin w,fun _ _ => hs_exact_scalar_graphs w pin,
    hs_exact_axis_inverse w pin,?_⟩
  intro F face
  obtain ⟨zero,one⟩ := hs_exact_bit_names w pin s k l face
  have v (Z : Prop) : VerifiedBit F Z ↔ Z := by
    rcases face with rfl|rfl
    · exact (hs_exact_verified s Z).1
    exact (hs_exact_verified s Z).2
  exact ⟨(v _).mpr h,(v _).mpr v,hs_exact_bit_operations w pin zero one⟩

#print axioms hs_exact_scalar_graphs
#print axioms hs_exact_verified
#print axioms hs_exact_register
#print axioms hs_exact_bit_names
#print axioms hs_exact_bit_operations
#print axioms hs_exact_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
