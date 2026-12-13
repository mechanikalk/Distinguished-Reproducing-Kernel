import NativeSightClose

/-! Both projective measurements have frame-independent graphs. Either table recovers the comparisons and arithmetic. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def WholeSpread (K : X → X → X → Prop) (x y z : X) :=
  ∀ e f o, Window K e f o → Returned (Links K) e f o x y z

def WholeQuadrance (K : X → X → X → Prop) (x y z : X) :=
  ∀ e f o, Window K e f o → PencilResidual (Links K) e f o x y z

def WholeMeasure (K L : X → X → X → Prop) :=
  Agree L (WholeSpread K) ∨ Agree L (WholeQuadrance K)

theorem Reflects.graphs (m : Reflects K) (w : Window K e f o) :
    Agree (WholeSpread K) (Returned (Links K) e f o) ∧
    Agree (WholeQuadrance K) (PencilResidual (Links K) e f o) := by
  constructor
  · intro x y z
    refine ⟨fun h => h e f o w,fun h a b c j => ?_⟩
    obtain ⟨rfl,rfl⟩ := m.marks w j
    exact ((pencil_values (m.tests j)).1 x y z).mpr (((pencil_values (m.tests w)).1 x y z).mp h)
  intro x y z
  refine ⟨fun h => h e f o w,fun h a b c j => ?_⟩
  obtain ⟨rfl,rfl⟩ := m.marks w j
  exact ((pencil_values (m.tests j)).2.1 x y z).mpr (((pencil_values (m.tests w)).2.1 x y z).mp h)

theorem Reflects.measure (m : Reflects K) (w : Window K e f o) (v : WholeMeasure K L) :
    PencilMeasure (Links K) e f o L :=
  v.imp (fun h x y z => (h x y z).trans ((m.graphs w).1 x y z))
    (fun h x y z => (h x y z).trans ((m.graphs w).2 x y z))

def UnmarkedOutput (K : X → X → X → Prop) :=
  (∀ x y, ∃ s q, WholeSpread K x y s ∧ WholeQuadrance K x y q) ∧
  ∀ L, WholeMeasure K L →
    Equivalent (Detected L) (Links K) ∧ Agree (Reconstruction L) K ∧
    Reflects (Reconstruction L) ∧ TableDrawings L ∧
    ∀ x y, DrawUnique L (WholeSpread K x y) ∧ DrawUnique L (WholeQuadrance K x y) ∧
      ∀ s q, WholeSpread K x y s → WholeQuadrance K x y q →
        ∃ e, TableOne L e ∧ DrawRead L DrawAdd s q e

theorem Reflects.arithmetic (m : Reflects K) : UnmarkedOutput K := by
  obtain ⟨e,f,o,w⟩ := m.window
  obtain ⟨S,R⟩ := m.graphs w
  have draw := m.draw w
  constructor
  · intro x y
    obtain ⟨⟨s,_,hs,_⟩,q,_,hq,_⟩ := draw.1 x y
    exact ⟨s,q,(S x y s).mpr hs,(R x y q).mpr hq⟩
  intro L v
  have u := m.measure w v
  obtain ⟨links,rebuild,laws,marks,_,sum⟩ := draw.2 L u
  refine ⟨links,rebuild,m.congr (fun a b c => (rebuild a b c).symm),laws,?_⟩
  intro x y
  have d := matches_drawings (m.tests w) u
  refine ⟨draw_unique d (S x y) (draw.1 x y).1,draw_unique d (R x y) (draw.1 x y).2,?_⟩
  exact fun s q hs hq => ⟨e,(marks.2.1 e).mpr rfl,sum x y s q ((S x y s).mp hs) ((R x y q).mp hq)⟩

theorem whole_unique (m : Reflects K) (n : Reflects L) {T : X → X → X → Prop}
    (u : WholeMeasure K T) (v : WholeMeasure L T) : Agree K L :=
  fun x y z => ((m.arithmetic.2 T u).2.1 x y z).symm.trans ((n.arithmetic.2 T v).2.1 x y z)

theorem Reflects.recovered (m : Reflects K) (r : Reply K L) : UnmarkedOutput L :=
  (m.fold r).1.arithmetic

#print axioms WholeSpread
#print axioms WholeQuadrance
#print axioms WholeMeasure
#print axioms Reflects.graphs
#print axioms Reflects.measure
#print axioms UnmarkedOutput
#print axioms Reflects.arithmetic
#print axioms whole_unique
#print axioms Reflects.recovered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
