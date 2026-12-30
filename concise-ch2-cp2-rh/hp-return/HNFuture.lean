import HNBlind

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y : X}
variable {α : Type} {I : α → Prop} {ν : α}
variable {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {N U V Y Z : (X × (α → X)) × (X × (α → X))}
variable {Δ : ((X × (α → X)) × (X × (α → X))) →
    ((X × (α → X)) × (X × (α → X))) → Prop}

/-- Retain a nonempty family of observer pairs. Each pair agrees on the
    orbit and the family determines both observers up to weighted rows. -/
def HNView (Q : X → X → Prop) (e o : X) {α : Type} (I : α → Prop)
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (N : (X × (α → X)) × (X × (α → X)))
    (Δ : ((X × (α → X)) × (X × (α → X))) →
      ((X × (α → X)) × (X × (α → X))) → Prop) : Prop :=
  (∃ U V, Δ U V) ∧
    (∀ U V, Δ U V → HNBlind Q e o F R N U V) ∧
    (∀ U V Y Z, Δ U V → Δ Y Z → HKSame Q e o I U Y ∧ HKSame Q e o I V Z)

/-- Advance both observers, keeping every possible output. -/
def HNForward (Q : X → X → Prop) (e o : X) {α : Type}
    (F : (α → X → Prop) → X → Prop) (R : (α → X) → (α → X) → Prop)
    (Δ : ((X × (α → X)) × (X × (α → X))) →
      ((X × (α → X)) × (X × (α → X))) → Prop)
    (Y Z : (X × (α → X)) × (X × (α → X))) : Prop :=
  ∃ U V, Δ U V ∧ HOAction Q e o F R U Y ∧ HOAction Q e o F R V Z

/-- Agreement of the weighted input rows transfers the adjoint test
    from one input to the other. This determines the output rows. -/
theorem hn_advance (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (same : HKSame Q e o I U V) (uy : HOAction Q e o F R U Y)
    (vz : HOAction Q e o F R V Z) : HKSame Q e o I Y Z := by
  obtain ⟨_,yb⟩ := total Y uy.2.1
  obtain ⟨_,zc⟩ := total Z vz.2.1
  refine hk_only w idx (hk_symmetry w idx uy) ⟨uy.1,vz.2.1,?_⟩ yb zc
  intro B C bc a b zb uc
  obtain ⟨_,vc⟩ := ht_pair_total w idx (ho_valid vz.1) (ho_valid bc.2.1)
  exact am_trans ((hk_symmetry w idx vz).2.2 B C bc _ _ zb vc)
    (am_rev (hk_pair_change w idx same uc vc))

theorem hn_forward (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (seed : HOSpace Q e o F R N) (view : HNView Q e o I F R N Δ) :
    HNView Q e o I F R N (HNForward Q e o F R Δ) := by
  obtain ⟨⟨U,V,uv⟩,blind,same⟩ := view
  obtain ⟨Y,uy⟩ := total U (blind U V uv).1
  obtain ⟨Z,vz⟩ := total V (blind U V uv).2.1
  refine ⟨⟨Y,Z,U,V,uv,uy,vz⟩,?_,?_⟩
  · rintro B C ⟨A,D₀,ad,ab,dc⟩
    exact hn_blind_step w idx total seed (blind A D₀ ad) ab dc
  rintro B C E G ⟨A,D₀,ad,ab,dc⟩ ⟨H,J,hj,he,jg⟩
  obtain ⟨ah,dj⟩ := same A D₀ H J ad hj
  exact ⟨hn_advance w idx total ah ab he,hn_advance w idx total dj dc jg⟩

theorem hn_singleton (w : rw_marked Q e o f M D P)
    (blind : HNBlind Q e o F R N U V) :
    HNView Q e o I F R N (fun Y Z => Y = U ∧ Z = V) := by
  refine ⟨⟨U,V,rfl,rfl⟩,?_,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact blind
  have same : ∀ B, HKSame Q e o I B B :=
    fun _ => ⟨fun _ _ _ _ a b => am_congr w a b am_refl am_refl,
      fun _ _ _ _ a b => am_congr w a b am_refl am_refl⟩
  rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨same _,same _⟩

/-- Agreement on the initial test reads precisely the scalar projections
    of the weighted midpoint entries. -/
theorem hn_midpoint (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (seed : HMProbe Q e o I F R ν N) (blind : HNBlind Q e o F R N U V)
    (j1 : am_mul Q e o U.1.1 (U.1.2 ν) x) (j2 : am_mul Q e o V.1.1 (V.1.2 ν) y) :
    ∀ a b, ap_value Q e o x e a → ap_value Q e o y e b → SameRow Q a b := by
  intro a b xa yb
  have ru := ho_valid blind.1
  have rv := ho_valid blind.2.1
  obtain ⟨_,un⟩ := ht_pair_total w idx ru (ho_valid seed.1)
  obtain ⟨_,vn⟩ := ht_pair_total w idx rv (ho_valid seed.1)
  have eq := blind.2.2 N (fun _ start _ => start) _ _ un vn
  exact am_trans (ap_unique w xa (seed.2.1 U x _ ru j1 un))
    (am_trans eq (ap_unique w (seed.2.1 V y _ rv j2 vn) yb))

#print axioms HNView
#print axioms HNForward
#print axioms hn_advance
#print axioms hn_forward
#print axioms hn_singleton
#print axioms hn_midpoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
