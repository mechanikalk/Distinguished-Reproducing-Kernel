import NativeDirectionCover
import NativeDirectionClear
import NativeDirectionCube
import NativeDirectionExtract

/-! A diagonal comparison of either signed table detects the orbits
of the table actions under three-coordinate definiteness. For a test
on the first column only, it suffices to start with a turning and to
exclude self-incidence on that column. -/
set_option genInjectivity false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Radial Same)
variable {X : Type} {Q S : X → X → Prop} {K : X → X → X → Prop}
variable {e f i x y : X}

def Diagonal (K : X → X → X → Prop) (x y : X) := ∃ z, K x x z ∧ K y y z

def AxialLabels (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x, Same Q e e x → ¬ Q x x ∧ ∃ y, Radial Q e y ∧ Diagonal K x y

variable (p : ReciprocalPanel Q e f i)
include p

theorem diagonal_of_action (b : Bool) (a : Agree K (Dual Q e b))
    (act : TableAction K S) (s : S x y) : Diagonal K x y := by
  obtain ⟨z,_,k,_⟩ := p.dual_value b x x
  have xx := (a x x z).mpr k
  exact ⟨z,xx,(act.compares s s z).mp xx⟩

theorem orbits (b : Bool) (a : Agree K (Dual Q e b)) (d : TripleDefinite Q e f) (x y : X) :
    (∃ S, TableAction K S ∧ S x y) ↔ Diagonal K x y := by
  constructor
  · rintro ⟨_,act,s⟩
    exact diagonal_of_action p b a act s
  · intro same
    obtain ⟨_,_,_,fx,fy,k,l⟩ := label_forms p b a same
    have eq := fixed_cube_definite p d (fixed_diagonal p b fx) (fixed_diagonal p b fy) k l
    obtain ⟨_,xx,yy⟩ := form_cancel p b (eq ▸ fx) fy
    obtain ⟨S,act,s⟩ := align_rows p (Basis.no_loops p d) xx yy
    exact ⟨S,action_of_pair p b a act,s⟩

theorem labels_iff (b : Bool) (a : Agree K (Dual Q e b)) (turn : Basis.Turning Q e f i) :
    AxialLabels Q e K ↔ Basis.Centered Q e := by
  constructor
  · intro test
    have clear := clear_from_column p turn (fun x col => (test x col).1)
    apply (sweep_iff p).mp
    intro x col
    obtain ⟨y,ry,same⟩ := (test x col).2
    obtain ⟨_,_,_,fx,fy,k,l⟩ := label_forms p b a same
    have eq := fixed_cube p clear turn (fixed_diagonal p b fx) (fixed_diagonal p b fy) k l
    obtain ⟨_,xx,yy⟩ := form_cancel p b (eq ▸ fx) fy
    obtain ⟨S,act,s⟩ := align_radial p clear xx yy
    exact ⟨S,y,bridge_of_pair p act,s,ry⟩
  · intro centered x _
    obtain ⟨y,S,ry,act,s⟩ := row_to_axis p centered x
    exact ⟨Basis.no_loops p ((Basis.centered_iff p).mp centered).1 x,
      y,ry,diagonal_of_action p b a (action_of_pair p b a act) s⟩

theorem period_iff (b : Bool) (a : Agree K (Dual Q e b)) :
    PeriodFour (KernelEdges K) S ↔ PeriodFour Q S := by
  constructor
  · rintro ⟨four,x,y,z,l,r,ne⟩
    exact ⟨fun _ _ _ _ _ j k m n => (label_rows p b a _ _).mp (four _ _ _ _ _ j k m n),
      x,y,z,l,r,fun eq => ne ((label_rows p b a _ _).mpr eq)⟩
  · rintro ⟨four,x,y,z,l,r,ne⟩
    exact ⟨fun _ _ _ _ _ j k m n => (label_rows p b a _ _).mpr (four _ _ _ _ _ j k m n),
      x,y,z,l,r,fun eq => ne ((label_rows p b a _ _).mp eq)⟩

theorem selected_iff_fresh (fresh : NoReturn Q e) (b : Bool) (a : Agree K (Dual Q e b)) :
    TableSelected K S ↔ SelectedMotion Q e f S := by
  constructor
  · rintro ⟨act,central,period⟩
    exact ⟨⟨(action_iff_fresh p fresh b a).mp act,
      fun T g => central T ((action_iff_fresh p fresh b a).mpr g)⟩,(period_iff p b a).mp period⟩
  · rintro ⟨⟨act,central⟩,period⟩
    exact ⟨(action_iff_fresh p fresh b a).mpr act,
      fun T g => central T ((action_iff_fresh p fresh b a).mp g),(period_iff p b a).mpr period⟩

theorem selected_iff (clean : ∀ x, ¬ Q x x) (b : Bool) (a : Agree K (Dual Q e b)) :
    TableSelected K S ↔ SelectedMotion Q e f S :=
  selected_iff_fresh p (p.no_return clean) b a

#print axioms Diagonal
#print axioms AxialLabels
#print axioms diagonal_of_action
#print axioms orbits
#print axioms labels_iff
#print axioms period_iff
#print axioms selected_iff_fresh
#print axioms selected_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
