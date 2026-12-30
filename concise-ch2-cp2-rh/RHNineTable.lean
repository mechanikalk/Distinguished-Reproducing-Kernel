import RHNineBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


def signed : Bool → F → F
  | false, a => a
  | true, a => neg a

def target (s : Bool) := signed s F.m

/-- These are proposed entries. The derivation from the two recovery
    operations, including the cubic and reciprocal, is a separate proof. -/
def entry (s : Bool) (x y : Pt) := axis (plus F.p (signed s (dot x y)))

def table (s : Bool) (x y z : Pt) := z = entry s x y

def E (s : Bool) := Contact.Agree (Links (table s))

variable {s : Bool} {x y k t : Pt}

theorem entry_unit (s : Bool) (x y : Pt) : entry s x y = I ↔ dot x y = F.z := by
  unfold entry
  cases dot x y <;> cases s <;> decide

theorem entry_contact (s : Bool) (x y : Pt) : O = entry s x y ↔ dot x y = target s := by
  unfold entry
  cases dot x y <;> cases s <;> decide

theorem constant_iff : ConstantRow (table s) x y ↔ x=O ∧ y=I := by
  constructor
  · intro h
    have eq := (h O).trans ((entry_unit s x O).mpr (dot_comm x O))
    exact ⟨(anisotropic x).mp ((entry_unit s x x).mp ((h x).symm.trans eq)),eq⟩
  rintro ⟨rfl,rfl⟩ v
  exact ((entry_unit s O v).mpr (dot_zero v)).symm

theorem nine_unit : hs_unit (table s) x ↔ x=I :=
  ⟨fun ⟨_,r⟩ => (constant_iff.mp r).2,fun h => ⟨O,constant_iff.mpr ⟨rfl,h⟩⟩⟩

theorem nine_edge : KernelEdges (table s) x y ↔ dot x y = target s := by
  constructor
  · rintro ⟨u,v,q,r⟩
    obtain ⟨rfl,rfl⟩ := constant_iff.mp r
    exact (entry_contact s x y).mp q
  exact fun p => ⟨O,I,(entry_contact s x y).mpr p,constant_iff.mpr ⟨rfl,rfl⟩⟩

theorem nine_link : Links (table s) x y ↔ dot x y = target s :=
  ⟨fun h => h.elim nine_edge.mp (fun r => (dot_comm x y).trans (nine_edge.mp r)),
    fun p => .inl (nine_edge.mpr p)⟩

theorem signed_test (s : Bool) (a b : F)
    (p : a = target s ↔ b = target s)
    (m : neg a = target s ↔ neg b = target s) : a=b := by
  revert p m
  cases a <;> cases b <;> cases s <;> decide

theorem opposite (s : Bool) (a : F) : a = target s → neg a ≠ target s := by
  cases s <;> cases a <;> decide

theorem minus_along (s : Bool) (k : Pt) : Contact.A (Links (table s)) k (scale .m k) := by
  right
  rintro ⟨u,ku,mu⟩
  have eq : dot (scale .m k) u = neg (dot k u) :=
    (dot_comm _ _).trans ((dot_scale u F.m k).trans (congrArg neg (dot_comm u k)))
  exact opposite s _ (nine_link.mp ku) (eq.symm.trans (nine_link.mp mu))

theorem read_dot (h : E s k x y) : dot k x = dot k y := by
  have test {u} (hu : Contact.A (Links (table s)) k u) :
      dot u x = target s ↔ dot u y = target s := by
    have a := nine_link.symm.trans ((h u hu).trans nine_link)
    exact ⟨fun p => (dot_comm u y).trans (a.mp ((dot_comm x u).trans p)),
      fun p => (dot_comm u x).trans (a.mpr ((dot_comm y u).trans p))⟩
  apply signed_test s _ _ (test (.inl (fun _ => Iff.rfl)))
  have b := test (minus_along s k)
  have eq (v : Pt) : dot (scale .m k) v = neg (dot k v) :=
    (dot_comm _ _).trans ((dot_scale v F.m k).trans (congrArg neg (dot_comm v k)))
  exact ⟨fun p => (eq y).symm.trans (b.mp ((eq x).trans p)),
    fun p => (eq x).symm.trans (b.mpr ((eq y).trans p))⟩

theorem nine_row : CalRow (E s) x y ↔ x=y := by
  constructor
  · intro r
    exact Prod.ext ((dot_i x).symm.trans ((read_dot (r I)).trans (dot_i y)))
      ((dot_j x).symm.trans ((read_dot (r J)).trans (dot_j y)))
  rintro rfl k t _
  exact Iff.rfl

#print axioms signed
#print axioms target
#print axioms entry
#print axioms table
#print axioms E
#print axioms entry_unit
#print axioms entry_contact
#print axioms constant_iff
#print axioms nine_unit
#print axioms nine_edge
#print axioms nine_link
#print axioms signed_test
#print axioms opposite
#print axioms minus_along
#print axioms read_dot
#print axioms nine_row
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
