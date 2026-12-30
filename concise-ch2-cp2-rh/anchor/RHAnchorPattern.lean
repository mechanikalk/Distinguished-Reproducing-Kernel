import RHAnchorCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Only comparisons of pairs of cell positions enter this test.
    A point can have several names. Two names represent one point
    when a total comparison-preserving relation can return both. -/
def PatternOpposite (E : X → X → X → X → Prop) (x y : X) :=
  let motion (S : X → X → Prop) :=
    (∀ p, ∃ q, S p q) ∧ (∀ {a b u v}, S a u → S b v → E a b u v)
  let row (p q : X) := ∃ S t, motion S ∧ S t p ∧ S t q
  let act (S : X → X → Prop) := motion S ∧ (∀ p, ∃ q, S q p) ∧
    ∀ {a b u v}, row a u → row b v → S a b → S u v
  ∃ R, act R ∧
    (∀ S, act S → ∀ {a b u v}, S a u → S b v → (R a b ↔ R u v)) ∧
    (∀ a b c d j, R a b → R b c → R c d → R d j → row j a) ∧
    (∃ a b c, R a b ∧ R b c ∧ ¬ row c a) ∧
    ∃ b, R x b ∧ R b y

/-- A pattern consists of coincidences of outputs, with no output
    names and no distinguished value. It determines the opposite. -/
theorem anchor_opposite {E : X → X → X → X → Prop}
    (face : hs_face K) (cells : ∀ x y u v, E x y u v ↔ ∃ z, K x y z ∧ K u v z) (x y : X) :
    PatternOpposite E x y ↔ hs_half K x y := by
  let motion (S : X → X → Prop) :=
    (∀ p, ∃ q, S p q) ∧ (∀ {a b u v}, S a u → S b v → E a b u v)
  let row (p q : X) := ∃ S t, motion S ∧ S t p ∧ S t q
  let act (S : X → X → Prop) := motion S ∧ (∀ p, ∃ q, S q p) ∧
    ∀ {a b u v}, row a u → row b v → S a b → S u v
  have iso (S : X → X → Prop) : motion S ↔ hs_isometry K S :=
    ⟨fun h => ⟨h.1,fun a b => (cells _ _ _ _).mp (h.2 a b)⟩,
     fun h => ⟨h.1,fun a b => (cells _ _ _ _).mpr (h.2 a b)⟩⟩
  have edges := hs_face_edges face
  have names (p q : X) : row p q ↔ SameRow (KernelEdges K) p q := by
    apply Iff.trans _ (edges.row p q).symm
    constructor
    · rintro ⟨S,t,h,a,b⟩
      exact ((hs_single_data face ((iso S).mp h)).2.1 t t p q a b).mp am_refl
    intro pq
    refine ⟨SameRow (Links K),p,(iso _).mpr ⟨fun t => ⟨t,am_refl⟩,?_⟩,am_refl,pq⟩
    intro a b u v au bv
    obtain ⟨_,_,_,_,_,_,_,w,h,d⟩ := hs_single_channel.mp face
    obtain ⟨z,k⟩ := hs_either_total w h (hs_forget_direction d) a b
    exact ⟨z,k,(hs_face_cells face au bv z).mp k⟩
  have actions (S : X → X → Prop) : act S ↔ TableAction K S := by
    constructor
    · rintro ⟨h,onto,keep⟩
      exact ⟨h.1,onto,fun a b => keep ((names _ _).mpr a) ((names _ _).mpr b),
        (hs_single_data face ((iso S).mp h)).2.2⟩
    intro h
    exact ⟨(iso S).mpr (hs_isometry_of face h),h.onto,
      fun a b => h.respects ((names _ _).mp a) ((names _ _).mp b)⟩
  constructor
  · rintro ⟨R,h,c,four,⟨p,q,r,pq,qr,ne⟩,xy⟩
    exact ⟨R,⟨(actions R).mp h,fun S g => c S ((actions S).mpr g),
      fun a b d j t i k l m => (names t a).mp (four a b d j t i k l m),
      p,q,r,pq,qr,fun eq => ne ((names _ _).mpr eq)⟩,xy⟩
  rintro ⟨R,⟨h,c,four,p,q,r,pq,qr,ne⟩,xy⟩
  exact ⟨R,(actions R).mpr h,fun S g => c S ((actions S).mp g),
    fun a b d j t i k l m => (names t a).mpr (four a b d j t i k l m),
    ⟨p,q,r,pq,qr,fun eq => ne ((names _ _).mp eq)⟩,xy⟩

#print axioms PatternOpposite
#print axioms anchor_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
