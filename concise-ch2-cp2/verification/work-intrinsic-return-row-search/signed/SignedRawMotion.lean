import SignedRawPath
import SignedRawBoth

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

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A motion preserving all the entries on one face also preserves
    all entries on the other. Its graph may omit redundant names. -/
theorem hs_raw_transport (s : rax_solution Q e K L) :
    Transport K R ↔ Transport L R := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨h,g⟩ := hs_face_of s
  constructor
  · intro move
    have iso : hs_isometry K R := by
      refine ⟨move.1,?_⟩
      intro x y u v xu yv
      obtain ⟨z,xy,_⟩ := (ac_total w x y).1
      have k := (first x y z).mpr xy
      exact ⟨z,k,(move.2.2 xu yv z).mp k⟩
    exact ⟨move.1,move.2.1,(hs_single_data g (((hs_same_group s R).1).mp iso)).2.2⟩
  intro move
  have iso : hs_isometry L R := by
    refine ⟨move.1,?_⟩
    intro x y u v xu yv
    obtain ⟨z,xy,_⟩ := (ac_total w x y).2
    have l := (second x y z).mpr xy
    exact ⟨z,l,(move.2.2 xu yv z).mp l⟩
  exact ⟨move.1,move.2.1,(hs_single_data h (((hs_same_group s R).1).mpr iso)).2.2⟩

theorem hs_raw_labels (face : hs_face K) :
    (∀ p q, K a p q ↔ K b p q) ↔ SameRow (KernelEdges K) a b := by
  constructor
  · intro all t
    constructor
    · rintro ⟨z,i,h,row⟩
      exact ⟨z,i,(all t z).mp h,row⟩
    rintro ⟨z,i,h,row⟩
    exact ⟨z,i,(all t z).mpr h,row⟩
  intro row p
  exact hs_face_cells face (((hs_face_edges face).row a b).mp row) am_refl

/-- The commuting test in the literal path formula has the same
    meaning on the two tables, even for unsaturated relations. -/
theorem hs_raw_commute (s : rax_solution Q e K L) :
    (∀ N, Transport K N → ∀ {x u v a b},
      R x u → N x v → N u a → R v b → ∀ p q, K a p q ↔ K b p q) ↔
    (∀ N, Transport L N → ∀ {x u v a b},
      R x u → N x v → N u a → R v b → ∀ p q, L a p q ↔ L b p q) := by
  obtain ⟨h,g⟩ := hs_face_of s
  have same (a b : X) : (∀ p q, K a p q ↔ K b p q) ↔ (∀ p q, L a p q ↔ L b p q) :=
    (hs_raw_labels h).trans ((hs_face_rows s a b).trans (hs_raw_labels g).symm)
  constructor
  · intro c N move x u v a b xu xv ua vb
    exact (same a b).mp (c N ((hs_raw_transport s).mpr move) xu xv ua vb)
  intro c N move x u v a b xu xv ua vb
  exact (same a b).mpr (c N ((hs_raw_transport s).mp move) xu xv ua vb)

/-- Test a partner path using only motions and centrality stated
    on that face. The compact face is recovered inside the proof. -/
theorem hs_raw_path_partner (s : rax_solution (Links K) e K L) : hs_path_return L := by
  obtain ⟨o,f,M,D,P,w,first,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro a b c x y ax cy
  have cell := (second b c y).mp cy
  obtain ⟨d,u,v,_,du,dv,xy,uv⟩ := hs_raw_close_partner w ((second a b x).mp ax) cell
  refine ⟨d,u,v,(second d b u).mpr du,(second b d v).mpr dv,?_⟩
  rintro R ⟨g,h⟩
  have move : Transport K R := (hs_raw_transport s).mpr g
  obtain ⟨i,ei⟩ := move.1 e
  have scale := (hs_raw_central w first second move ((hs_raw_commute s (R := R)).mpr h) ei).2
  obtain ⟨j,yj⟩ := move.1 y
  obtain ⟨k,vk⟩ := move.1 v
  have ry : Aligned (Links K) e y := by
    obtain ⟨_,_,_,_,_,_,r⟩ := cell
    exact ta_recip_axis w r
  have rv : Aligned (Links K) e v := by
    obtain ⟨_,_,_,_,_,_,r⟩ := dv
    exact ta_recip_axis w r
  obtain ⟨_,xj,uk⟩ := hs_raw_scale w xy uv (scale ry yj) (scale rv vk)
  obtain ⟨z,zx,_⟩ := (ac_total w x j).2
  exact ⟨j,k,z,yj,vk,(second x j z).mpr zx,(second u k z).mpr ((hs_raw_read w xj uk z).2 zx)⟩

#print axioms hs_raw_transport
#print axioms hs_raw_labels
#print axioms hs_raw_commute
#print axioms hs_raw_path_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
