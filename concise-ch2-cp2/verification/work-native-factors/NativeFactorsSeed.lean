import NativeFactorsGeometry

/-! Every label generated at the reference pair appears across the zero-displacement column. A row with only one possible output anywhere in the table therefore pins every reference label. -/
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

def RowBound (K : X → X → X → Prop) (e o : X) :=
  ∀ x z, K o x z → z=e

theorem lift_zero (p : Spine Q e f o) (a : Anchor Q e) (x : X)
    (s : GeneratedPair Q e f e f z) : LiftTable Q e f o x o z := by
  have r := (chart_identity p x x).mpr (fun _ => Iff.rfl)
  have act (w : X) : ContactLift Q o x o x w w := by
    have j := (point_shift p _ _ _).mpr ((sum_laws p).reversible.zero p.origin w).2
    have k := (read_pair p _ _ _).mpr (pair_origin p w)
    have t : ChartVector Q e o x o x w w :=
      ⟨o,o,w,o,o,k,.inl ⟨rfl,rfl⟩,j,(read_pair p _ _ _).mpr (pair_origin p x),
        .inl ⟨rfl,rfl⟩,j⟩
    exact (lift_vector p a r w w).mpr t
  exact .inr ⟨x,e,f,r,act e,act f,(exterior_iff p _ _ _).mpr s⟩

theorem bound_start (g : FactorGeometry Q e f o) (h : RowBound (LiftTable Q e f o) b j) :
    Start Q e f o := by
  have p := g.spine
  have eq := h o e (lift_zero p g.anchor j (generated_stable _ _ _).seed)
  have c := seed_commute p (fun z s => (h o z (lift_zero p g.anchor j s)).trans eq.symm)
  obtain ⟨_,_,ho,_,r,k⟩ := g.anchor
  exact ⟨weak_sketch_iff.mpr p,c,(contact_iff p).mpr ⟨_,_,ho,r,k⟩⟩

theorem bound_row (p : Spine Q e f o) (a : Anchor Q e) (v : Agree K (Dual Q e true))
    (b j : X) : RowBound K b j ↔ j=o ∧ b=e := by
  constructor
  · intro h
    apply (compact_row p a j b).mp
    intro y
    obtain ⟨_,_,t,_⟩ := compact_value p j y
    exact h _ _ ((v _ _ _).mpr t) ▸ t
  rintro ⟨rfl,rfl⟩ y z t
  exact compact_single p ((v _ _ _).mp t) (compact_at_origin p y).1

theorem bound_lift (g : FactorGeometry Q e f o) (b j : X) :
    RowBound (LiftTable Q e f o) b j ↔ Start Q e f o ∧ j=o ∧ b=e :=
  ⟨fun h => let s := bound_start g h
            ⟨s,(bound_row g.spine g.anchor (lift_dual s) b j).mp h⟩,
    fun ⟨s,r⟩ => (bound_row g.spine g.anchor (lift_dual s) _ _).mpr r⟩

#print axioms RowBound
#print axioms lift_zero
#print axioms bound_start
#print axioms bound_row
#print axioms bound_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
