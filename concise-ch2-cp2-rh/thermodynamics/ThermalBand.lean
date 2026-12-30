import ThermalCellProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Finite sums of the two readings on measured factors.
    The endpoints can be weakened outwards on each factor.
    The relation is generated using only single cells and joins. -/
def RadialBand (Q : X → X → Prop) (e o H l u : X) : Prop :=
  ∀ P : X → X → X → Prop,
    (∀ h q r a b, RadialCell Q e o h q r → RadialLe Q e o a q → RadialLe Q e o r b → P h a b) →
    (∀ h k x a b c d i j, P h a b → P k c d → am_mul Q e o h k x →
      IntrinsicSum Q a c i → IntrinsicSum Q b d j → P x i j) → P H l u

theorem thermal_band_base (cell : RadialCell Q e o h q r)
    (lq : RadialLe Q e o l q) (ru : RadialLe Q e o r u) : RadialBand Q e o h l u :=
  fun _ base _ => base _ _ _ _ _ cell lq ru

theorem thermal_band_point (w : rw_marked Q e o f M D P)
    (cell : RadialCell Q e o h q r) : RadialBand Q e o h q r :=
  thermal_band_base cell (thermal_le_same w am_refl) (thermal_le_same w am_refl)

theorem thermal_band_join (first : RadialBand Q e o h a b) (next : RadialBand Q e o k c d)
    (hk : am_mul Q e o h k H) (ac : IntrinsicSum Q a c l) (bd : IntrinsicSum Q b d u) :
    RadialBand Q e o H l u :=
  fun R base step => step _ _ _ _ _ _ _ _ _ (first R base step) (next R base step) hk ac bd

theorem thermal_band_induct (band : RadialBand Q e o H l u) (R : X → X → X → Prop)
    (base : ∀ h q r a b, RadialCell Q e o h q r → RadialLe Q e o a q → RadialLe Q e o r b →
      R h a b)
    (step : ∀ h k x a b c d i j, RadialBand Q e o h a b → R h a b →
      RadialBand Q e o k c d → R k c d → am_mul Q e o h k x →
      IntrinsicSum Q a c i → IntrinsicSum Q b d j → R x i j) : R H l u := by
  suffices both : RadialBand Q e o H l u ∧ R H l u from both.2
  refine band (fun x y z => RadialBand Q e o x y z ∧ R x y z) ?_ ?_
  · exact fun _ _ _ _ _ cell low high => ⟨thermal_band_base cell low high,
      base _ _ _ _ _ cell low high⟩
  exact fun _ _ _ _ _ _ _ _ _ p q hk ac bd => ⟨thermal_band_join p.1 q.1 hk ac bd,
    step _ _ _ _ _ _ _ _ _ p.1 p.2 q.1 q.2 hk ac bd⟩

/-- Every product still refers to a single measured shell.
    Its direct quadrance lies below the upper reading, and its
    squared radius lies above the lower reading. -/
theorem thermal_band_edges (w : rw_marked Q e o f M D P)
    (band : RadialBand Q e o H l u) :
    ∃ q r, RadialCell Q e o H q r ∧ RadialLe Q e o q u ∧ RadialLe Q e o l r := by
  refine band (fun h a b =>
    ∃ q r, RadialCell Q e o h q r ∧ RadialLe Q e o q b ∧ RadialLe Q e o a r) ?_ ?_
  · intro h q r a b cell low high
    obtain ⟨_,_,_,_,_,g,_,qg,ng⟩ := thermal_cell_read w cell
    have qr : RadialLe Q e o q r := ⟨g,ng,qg⟩
    exact ⟨q,r,cell,thermal_le_trans w qr high,thermal_le_trans w low qr⟩
  intro h k x a b c d i j p q hk ac bd
  obtain ⟨A,B,left,ab,ba⟩ := p
  obtain ⟨C,F,right,cd,dc⟩ := q
  obtain ⟨Y,Z,m,n,U,V,prod,_,_,yl,zu,ym,vn,nm,nn⟩ := thermal_cell_product w left right hk
  exact ⟨Y,Z,prod,thermal_le_trans w ⟨m,nm,ym⟩ (thermal_le_add w ab cd yl bd),
    thermal_le_trans w (thermal_le_add w ba dc ac zu) ⟨n,nn,vn⟩⟩

#print axioms RadialBand
#print axioms thermal_band_base
#print axioms thermal_band_point
#print axioms thermal_band_join
#print axioms thermal_band_induct
#print axioms thermal_band_edges
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
