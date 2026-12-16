import SignedLiteralPath
import ReturnOrbitSignSum
import OrderedCentre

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

open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- On a marked return the original labels distinguish exactly the
    same rows as the contact relation. The zero column suffices to
    recover contact from equality of label rows. -/
theorem hs_path_rows (r : ReturnsAt K e f o) :
    (∀ p q, K a p q ↔ K b p q) ↔ SameRow (Links K) a b := by
  constructor
  · intro same t
    exact (compact_link r).symm.trans ((same t o).trans (compact_link r))
  intro row p q
  exact r.rows.2.2 row (show SameRow (Links K) p p from fun _ => Iff.rfl) q

theorem hs_path_center (r : ReturnsAt K e f o) :
    (Transport K M ∧ ∀ N, Transport K N → ∀ {x u v a b},
      M x u → N x v → N u a → M v b → ∀ p q, K a p q ↔ K b p q) ↔
    CentralMotion K M := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,fun N n {_ _ _ _ _} xu xv ua vb => (hs_path_rows r).mp (h N n xu xv ua vb)⟩
  rintro ⟨t,h⟩
  exact ⟨t,fun N n {_ _ _ _ _} xu xv ua vb => (hs_path_rows r).mpr (h N n xu xv ua vb)⟩

/-- The endpoint and its two labels precede the quantifier over
    motions. Only the reading of those labels can vary with the motion. -/
theorem hs_path_expand (r : ReturnsAt K e f o) :
    hs_path_return K ↔ ∀ a b c x y, K a b x → K b c y →
      ∃ d u v, K d b u ∧ K b d v ∧
        ∀ M, CentralMotion K M → ∃ j k z, M y j ∧ M v k ∧ K x j z ∧ K u k z := by
  constructor
  · intro h a b c x y ax cy
    obtain ⟨d,u,v,l,m,test⟩ := h a b c x y ax cy
    exact ⟨d,u,v,l,m,fun M g => test M ((hs_path_center r).mpr g)⟩
  intro h a b c x y ax cy
  obtain ⟨d,u,v,l,m,test⟩ := h a b c x y ax cy
  exact ⟨d,u,v,l,m,fun M g => test M ((hs_path_center r).mp g)⟩

/-- Central motions scale all points by the same multiplier. Equality
    of the old pairings survives moving just the second slot. -/
theorem hs_path_move (r : ReturnsAt K e f o) (same : SameProbes (Links K) x y u v)
    (g : CentralMotion K M) (yj : M y j) (vk : M v k) :
    SameProbes (Links K) x j u k := by
  have p := r.spine
  obtain ⟨a,ea⟩ := g.1.1 e
  have sc := (ordered_central_read r g ea).2
  obtain ⟨b,_,yx,_⟩ := pair_value p y x
  have vu := (probe_pair p (ro_sign_flip p same) b).mp yx
  obtain ⟨t,atb⟩ := p.product (sc _ _ yj).1 yx.1
  have jx := scale_pairing_left p (sc _ _ yj) yx atb
  have ku := scale_pairing_left p (sc _ _ vk) vu atb
  exact ro_sign_flip p ((probe_equal p jx ku).mpr rfl)

theorem hs_path_read (r : ReturnsAt K e f o) (same : SameProbes (Links K) x y u v)
    (M : X → X → Prop) (g : CentralMotion K M) :
    ∃ j k z, M y j ∧ M v k ∧ K x j z ∧ K u k z := by
  obtain ⟨j,yj⟩ := g.1.1 y
  obtain ⟨k,vk⟩ := g.1.1 v
  obtain ⟨z,xj⟩ := Escape.table_value r x j
  exact ⟨j,k,z,yj,vk,xj,((cl_copy r (hs_path_move r same g yj vk) z).1).mp xj⟩

/-- A match for some representatives gives the same compact label
    for any chosen representatives of those two moved rows. -/
theorem hs_path_representatives (r : ReturnsAt K e f o)
    (test : ∃ i l t, M y i ∧ M v l ∧ K x i t ∧ K u l t)
    (g : CentralMotion K M) (yj : M y j) (vk : M v k) :
    ∃ t, K x j t ∧ K u k t := by
  obtain ⟨i,l,t,yi,vl,xi,ul⟩ := test
  have rows := Transport.links g.1
  have left : SameRow (Links K) x x := fun _ => Iff.rfl
  have right : SameRow (Links K) u u := fun _ => Iff.rfl
  exact ⟨t,(r.rows.2.2 left (rows.same_row yi yj) t).mp xi,
    (r.rows.2.2 right (rows.same_row vl vk) t).mp ul⟩

#print axioms hs_path_rows
#print axioms hs_path_center
#print axioms hs_path_expand
#print axioms hs_path_move
#print axioms hs_path_read
#print axioms hs_path_representatives
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
