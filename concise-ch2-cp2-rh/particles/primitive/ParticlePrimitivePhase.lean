import ParticlePrimitiveSquare
import ParticlePrimitiveOrbit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The previously recovered perpendicular motion supplies an actual
    reversed action. Its sign law gives the unit cells by the converse. -/
theorem particle_reverse_exists (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ R', ReverseReading K L R' ∧ ∀ x y, R' x y → K x y e ∧ L x y e := by
  obtain ⟨R,rot,twice,flip⟩ := hs_perp_exists w
  have rev := (particle_reverse_pair w kc lp (R':=R) rot.1.left).mpr flip
  exact ⟨R,rev,(particle_reverse_square w kc lp rev).mpr (fun _ _ _ h k => twice h k)⟩

theorem particle_reverse_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (uu : ap_value Q e o u u e) (uv : R' u v) :
    PlaneFrame Q e o e u v := by
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  exact ⟨am_one_live w,uu,(flip uv uv e).mp uu,(particle_unit_cells w kc lp).mp (cells u v uv)⟩

/-- One scalar of unit norm can change the orientation of every
    output together. The resulting map still passes both tests. -/
theorem particle_reverse_phase (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (rev : ReverseReading K L R')
    (cells : ∀ x y, R' x y → K x y e ∧ L x y e) (phase : NormAt Q e o a e) :
    ∃ S', ReverseReading K L S' ∧ (∀ x y, S' x y → K x y e ∧ L x y e) ∧
      ∀ x y, S' x y ↔ ∃ z, R' x z ∧ am_mul Q e o a z y := by
  let S := fun x y => ∃ z, R' x z ∧ am_mul Q e o a z y
  obtain ⟨b,ab,prod⟩ := phase
  have ra := ad_axis w prod
  have all : ∀ x, ∃ y, S x y := by
    intro x
    obtain ⟨z,xz⟩ := rev.1 x
    obtain ⟨y,az,_⟩ := am_total w ra z
    exact ⟨y,z,xz,az⟩
  have act := (hs_phase_central w kc lp ab prod (R:=am_mul Q e o a) (fun _ _ => Iff.rfl)).1
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  refine ⟨S,(particle_reverse_pair w kc lp all).mpr ?_,?_,fun _ _ => Iff.rfl⟩
  · rintro x y p q ⟨u,xu,au⟩ ⟨v,yv,av⟩ c
    exact (flip xu yv c).trans (particle_primitive_move w kc lp act au v q av c)
  rintro x y ⟨z,xz,az⟩
  have perp := (particle_unit_cells w kc lp).mp (cells x z xz)
  exact (particle_unit_cells w kc lp).mpr (ah_right w perp ab az am_zero_left)

/-- Every allowed ordered unit pair occurs on a global reversal.
    The construction uses one phase for the whole action. -/
theorem particle_reverse_all (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (uu : ap_value Q e o u u e) :
    PlaneFrame Q e o e u v ↔
    (∃ R', ReverseReading K L R' ∧ (∀ x y, R' x y → K x y e ∧ L x y e) ∧ R' u v) := by
  constructor
  · intro basis
    obtain ⟨R,rev,cells⟩ := particle_reverse_exists w kc lp
    obtain ⟨y,uy⟩ := rev.1 u
    obtain ⟨a,unit,ay⟩ := frame_phase w (particle_reverse_frame w kc lp rev cells uu uy) basis
    obtain ⟨S,other,hits,graph⟩ := particle_reverse_phase w kc lp rev cells unit
    exact ⟨S,other,hits,(graph _ _).mpr ⟨y,uy,ay⟩⟩
  rintro ⟨R,rev,cells,uv⟩
  exact particle_reverse_frame w kc lp rev cells uu uv

#print axioms particle_reverse_exists
#print axioms particle_reverse_frame
#print axioms particle_reverse_phase
#print axioms particle_reverse_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
