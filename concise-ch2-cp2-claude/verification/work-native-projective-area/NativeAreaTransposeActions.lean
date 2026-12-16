import NativeAreaTransposeLabels

/-! Even the selected motions and the projection onto the unit column
survive transposition. The recovered geometry still reproduces the
original labels. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v : X}
variable {K : X → X → X → Prop} {S : X → X → Prop}

theorem transpose_keeps : KeepsLabels K S ↔ KeepsLabels (Transposed K) S :=
  ⟨fun h _ _ _ _ sx sy => h sy sx,fun h _ _ _ _ sx sy => h sy sx⟩

variable (p : ReciprocalPanel Q e f i) (b : Bool) (a : Agree K (Dual Q e b))
include p b a

theorem transpose_actions (S : X → X → Prop) :
    TableAction K S ↔ TableAction (Transposed K) S := by
  have h := transpose_kernel p b a
  exact ⟨fun k => ⟨k.total,k.onto,fun l r => k.respects ((h.row _ _).mpr l) ((h.row _ _).mpr r),
      (transpose_keeps (K:=K) (S:=S)).mp k.compares⟩,
    fun k => ⟨k.total,k.onto,fun l r => k.respects ((h.row _ _).mp l) ((h.row _ _).mp r),
      (transpose_keeps (K:=K) (S:=S)).mpr k.compares⟩⟩

theorem transpose_selected (S : X → X → Prop) :
    TableSelected K S ↔ TableSelected (Transposed K) S := by
  have h := transpose_kernel p b a
  have act := transpose_actions p b a
  constructor
  · rintro ⟨g,c,four,x,y,z,l,r,ne⟩
    exact ⟨(act _).mp g,fun T d => c T ((act _).mpr d),
      fun _ _ _ _ _ a b d e => (h.row _ _).mp (four _ _ _ _ _ a b d e),
      x,y,z,l,r,fun eq => ne ((h.row _ _).mpr eq)⟩
  · rintro ⟨g,c,four,x,y,z,l,r,ne⟩
    exact ⟨(act _).mpr g,fun T d => c T ((act _).mp d),
      fun _ _ _ _ _ a b d e => (h.row _ _).mpr (four _ _ _ _ _ a b d e),
      x,y,z,l,r,fun eq => ne ((h.row _ _).mp eq)⟩

theorem transpose_movable (x y : X) : Movable K x y ↔ Movable (Transposed K) x y :=
  exists_congr fun S => and_congr (transpose_actions p b a S) Iff.rfl

theorem transpose_projects : Projects Q e (Transposed K) := by
  intro x y z entry
  obtain ⟨_,_,d,_⟩ := p.dual_value b x y
  have l := (a _ _ _).mpr d
  have c := transpose_star p b a l entry
  obtain ⟨t,pair,k⟩ := ((calibrate p b).mp a).2.1 _ _ _ l
  exact ⟨t,pair,(transpose_label p b a c t e).mp k⟩

theorem transpose_probes : HitRule Q (Transposed K) ∧ SilentRule Q (Transposed K) := by
  apply (projects_iff_rules p _ _).mp (transpose_projects p b a)
  · exact fun x y => (transpose_value p b a x y).imp fun _ h => h.2.1
  · exact fun x _ _ _ r s => p.dual_unique ((a e x _).mp r) ((a e x _).mp s)

omit p b a in
theorem transpose_diagonal : Diagonal K x y ↔ Diagonal (Transposed K) x y := Iff.rfl

#print axioms transpose_keeps
#print axioms transpose_actions
#print axioms transpose_selected
#print axioms transpose_movable
#print axioms transpose_projects
#print axioms transpose_probes
#print axioms transpose_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
