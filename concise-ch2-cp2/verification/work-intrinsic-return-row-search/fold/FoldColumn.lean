import FoldReproduce
import NativeOrbitReturnBase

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

/-- A representative a at the reference gives exactly the same
    possible answers to every paired probe, including when the
    motions have several images. -/
theorem hs_column_pair (h : SymmetryPairing K e x y a) :
    SymmetryPairing K e x y b ↔ SymmetryPairing K e a e b := by
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro k M N t u m mt mu
    obtain ⟨v,mv⟩ := m.1.1 y
    exact (h.2 M N u v m mu mv).symm.trans (k M N t v m mt mv)
  intro k M N t u m mt mu
  exact (h.2 M N t u m mt mu).trans (k M N t t m mt mt)

/-- The two sides have precisely the same possible shifted entries.
    Neither the existence of a shift nor a selected scalar is needed. -/
theorem hs_column_entry (h : SymmetryPairing K e x y a) :
    JointEntry K e f o x y b ↔ JointEntry K e f o a e b :=
  exists_congr fun _ => exists_congr fun _ => and_congr (hs_column_pair h) Iff.rfl

/-- Every actual reading already supplies the addresses and a
    representative in the reference column. In the reverse direction
    the very same stopping witness and path work at the original pair. -/
theorem hs_column_read :
    JointRead K e f o x y z ↔ Address K e x ∧ Address K e y ∧
      ∃ a, SymmetryPairing K e x y a ∧ JointRead K e f o a e z := by
  constructor
  · rintro ⟨ax,ay,h,t,b,unit,stop,entry,path⟩
    obtain ⟨w,_,ee,_⟩ := id unit
    obtain ⟨a,_,xy,_⟩ := id entry
    exact ⟨ax,ay,a,xy,⟨a,(hs_column_pair xy).mp xy⟩,⟨w,ee⟩,
      h,t,b,unit,stop,(hs_column_entry xy).mp entry,path⟩
  rintro ⟨ax,ay,a,xy,_,_,h,t,b,unit,stop,entry,path⟩
  exact ⟨ax,ay,h,t,b,unit,stop,(hs_column_entry xy).mpr entry,path⟩

/-- Tracking preserves the reference line even before any return. -/
theorem hs_column_output (read : JointRead K e f o x y z) : Radial (Links K) e z := by
  obtain ⟨_,_,_,_,_,_,_,_,track⟩ := read
  refine track (fun a _ => Radial (Links K) e a) (.inl rfl) ?_
  rintro _ _ _ _ _ ⟨_,_,_,_,_,_,h,_⟩ _
  exact h.1

/-- Separate the reconstruction of old labels from the evaluation
    of the rule. Only entries with both a radial input and a radial
    answer have to be evaluated. Neither part presumes totality. -/
theorem hs_column_raw :
    Agree K (JointRead K e f o) ↔
      (∀ x y z, K x y z ↔ Radial (Links K) e z ∧ Address K e x ∧ Address K e y ∧
        ∃ a, SymmetryPairing K e x y a ∧ K a e z) ∧
      (∀ a z, Radial (Links K) e a → Radial (Links K) e z →
        (K a e z ↔ JointRead K e f o a e z)) := by
  constructor
  · intro eq
    refine ⟨fun x y z => ?_,fun a z _ _ => eq a e z⟩
    constructor
    · intro k
      have read := (eq x y z).mp k
      obtain ⟨ax,ay,a,h,r⟩ := hs_column_read.mp read
      exact ⟨hs_column_output read,ax,ay,a,h,(eq a e z).mpr r⟩
    rintro ⟨_,ax,ay,a,h,k⟩
    exact (eq x y z).mpr (hs_column_read.mpr ⟨ax,ay,a,h,(eq a e z).mp k⟩)
  rintro ⟨copy,col⟩ x y z
  constructor
  · intro k
    obtain ⟨rz,ax,ay,a,h,l⟩ := (copy x y z).mp k
    exact hs_column_read.mpr ⟨ax,ay,a,h,(col a z h.1 rz).mp l⟩
  intro read
  have rz := hs_column_output read
  obtain ⟨ax,ay,a,h,r⟩ := hs_column_read.mp read
  exact (copy x y z).mpr ⟨rz,ax,ay,a,h,(col a z h.1 rz).mpr r⟩

/-- Saturation requires only forward preservation of a positive
    contact in one slot. The reverse implication follows by symmetry,
    and the raw reading propagates the literal output labels. -/
theorem hs_column_motion :
    OrbitEquation K e f o ↔ Agree K (JointRead K e f o) ∧
      ∀ x y t, Variation K e f x y → Links K x t → Links K y t := by
  constructor
  · intro g
    exact ⟨g.read,fun _ _ t h => ((Transport.links g.motion).edge h (variation_self K e f t)).mp⟩
  rintro ⟨raw,edge⟩ x y z
  have rows {a b : X} (path : ChainAt K e f a b) : SameRow (Links K) a b :=
    path (SameRow (Links K) a) (fun i j v old t =>
      (old t).trans ⟨edge i j t v,edge j i t v.symm⟩) (fun _ => Iff.rfl)
  constructor
  · intro k
    exact ⟨x,y,chain_at_self K e f x,chain_at_self K e f y,(raw x y z).mp k⟩
  rintro ⟨u,v,xu,yv,r⟩
  exact (raw x y z).mpr ((joint_read_rows e f o (rows xu) (rows yv) z).mpr r)

/-- An exact decomposition on an arbitrary table. Even the empty
    table is allowed. The last clause is the only one using the scan. -/
theorem hs_column_orbit :
    OrbitEquation K e f o ↔
      (∀ x y t, Variation K e f x y → Links K x t → Links K y t) ∧
      (∀ x y z, K x y z ↔ Radial (Links K) e z ∧ Address K e x ∧ Address K e y ∧
        ∃ a, SymmetryPairing K e x y a ∧ K a e z) ∧
      (∀ a z, Radial (Links K) e a → Radial (Links K) e z →
        (K a e z ↔ JointRead K e f o a e z)) := by
  constructor
  · intro g
    exact ⟨(hs_column_motion.mp g).2,hs_column_raw.mp g.read⟩
  rintro ⟨edge,rest⟩
  exact hs_column_motion.mpr ⟨hs_column_raw.mpr rest,edge⟩

#print axioms hs_column_pair
#print axioms hs_column_entry
#print axioms hs_column_read
#print axioms hs_column_output
#print axioms hs_column_raw
#print axioms hs_column_motion
#print axioms hs_column_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
