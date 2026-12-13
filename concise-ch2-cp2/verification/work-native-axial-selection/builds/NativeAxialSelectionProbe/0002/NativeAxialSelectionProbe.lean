import NativeAxialSelectionIsometry

/-! A single common diagonal hit detects agreement of origin labels whenever the first point is live. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def RadialProbe (Q : X → X → Prop) (e : X) :=
  ∀ D, Bridge Q Q D → (∀ {a b}, D a b → Radial Q a b) →
    ∀ {x y}, Radial Q e x → D x y → ¬ Origin Q x → CommonHit Q x x y y

theorem common_diagonal_labels (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A)
    (nx : ¬ Origin Q x) : CommonHit Q x x y y ↔ ∃ z, A o x z ∧ A o y z := by
  have p := h.spine
  obtain ⟨a,ra,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  refine Iff.trans ?_ ((probe_equal p xx yy).trans (marks_origin h vA xx yy).symm)
  refine ⟨common_probes p,?_⟩
  intro same
  have na : ¬ Origin Q a := fun ha => nx (diagonal_null p (p.pin ha ▸ xx))
  obtain ⟨_,adj⟩ := adjoint_exists p ra
  obtain ⟨_,_,_,m,mo,mt,_,ta,_⟩ := axial_contact p h.anchor adj na
  obtain ⟨D,d,dt⟩ := p.moves.dilations _ (p.parallel_axis m mo (.inl rfl) mt)
  have hit := (probe_at xx d dt).mpr (p.symmetric ta)
  exact ⟨D,d,hit,(same D d).mp hit⟩

theorem radial_probe_iff (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) :
    RadialProbe Q e ↔ RadialLabels A Q e o := by
  constructor
  · intro s D d r x y rx dx z l
    rcases h.spine.split rx with hx|nx
    · have eq := (h.spine.pin hx).trans (h.spine.pin ((d.origin dx).mp hx)).symm
      exact eq ▸ l
    obtain ⟨w,k,b⟩ := (common_diagonal_labels h vA nx).mp (s D d r rx dx nx)
    obtain ⟨_,_,g,_⟩ := h.arithmetic.values o x
    have v := measurement_values (A:=A) h g
    rcases vA with a|a
    · exact (((v.1 a w).mp k).trans ((v.1 a z).mp l).symm) ▸ b
    exact (((v.2 a w).mp k).trans ((v.2 a z).mp l).symm) ▸ b
  intro s D d r x y rx dx nx
  obtain ⟨z,l⟩ := (graph_local h vA).1 o x
  exact (common_diagonal_labels h vA nx).mpr ⟨z,l,s D d r rx dx z l⟩

theorem radial_probe_unit (p : Spine Q e f o) (anc : Anchor Q e) :
    RadialProbe Q e ↔
      ∀ {i j x u t}, Adjoint Q e f i j → Times Q e f i j e →
        Adjoint Q e f x u → Times Q e f x u t → CommutesAt Q e f i t := by
  have h := spine_geometry p anc
  have v : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  exact (radial_probe_iff h v).trans (radial_labels_iff h v)

#print axioms RadialProbe
#print axioms common_diagonal_labels
#print axioms radial_probe_iff
#print axioms radial_probe_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
