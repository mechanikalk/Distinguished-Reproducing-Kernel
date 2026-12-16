import ReturnPolarityBase
import ReturnUniformRigidPair

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {P R U V A B T : X → X → Prop}

/-- Zero has one name. Commutativity on rows thus reverses an
    opposite exactly, even when the other points have repeated names. -/
theorem po_neg_symm (g : gr_base Q e o M) (xy : po_neg Q o x y) : po_neg Q o y x := by
  have l := uf_addition g
  obtain ⟨z,yx⟩ := l.reversible.total y x
  have z0 := (uf_classify g z).1.mp (fun t h => l.origin t ((l.comm xy yx t).mpr h))
  exact z0 ▸ yx

theorem po_neg_parallel (g : gr_base Q e o M) :
    Generation.Parallel Q (po_neg Q o) ∧ po_neg Q o o o := by
  have l := uf_addition g
  have r := l.reversible
  refine ⟨⟨fun x => r.onto x o,fun y => (r.onto y o).imp fun _ => po_neg_symm g,?_⟩,
    (r.zero l.origin o).1⟩
  intro k x y u v nk xu yv
  have step {a b c d : X} (ac : po_neg Q o a c) (bd : po_neg Q o b d)
      (s : Same Q k a b) : Same Q k c d := by
    obtain ⟨w,ad⟩ := r.total a d
    exact r.back nk ac ad (r.compatible nk (flip s) ident bd ad)
  exact ⟨step xu yv,step (po_neg_symm g xu) (po_neg_symm g yv)⟩

/-- The other component can also be read backwards. The union with
    its reverse keeps both outputs available on their original names. -/
theorem po_neg_partner (g : gr_base Q e o M) :
    ∃ V, sc_pair Q V (po_neg Q o) ∧ ∀ {x y}, V x y → V y x := by
  obtain ⟨p,oo⟩ := po_neg_parallel g
  obtain ⟨V,v⟩ := uf_rigid_pair g p oo
  have d := sc_swap g.1 v
  refine ⟨fun x y => V x y ∨ V y x,⟨⟨?_,?_,?_⟩,d.2.1,?_⟩,fun h => h.elim Or.inr Or.inl⟩
  · exact fun x => (d.1.1 x).imp fun _ => Or.inl
  · exact fun y => (d.1.2.1 y).imp fun _ => Or.inl
  · rintro x y (xy|yx) k
    · exact d.1.2.2 xy k
    exact (d.1.2.2 yx k).symm
  rintro x y u v (xu|ux) yv
  · exact d.2.2 xu yv
  exact (d.2.2 ux (po_neg_symm g yv)).symm

/-- An interchange fixes the sum of its endpoints. If this is a live
    row, the entire action is stationary and so is its paired action. -/
theorem po_neg_equal (g : gr_base Q e o M) (d : sc_pair Q V (po_neg Q o))
    (xy : V x y) (yx : V y x) (xz : po_neg Q o x z) : SameRow Q y z := by
  have l := uf_addition g
  obtain ⟨s,sum⟩ := l.reversible.total x y
  rcases (uf_classify g s).2 with eq|⟨k,sk⟩
  · subst s
    exact l.cancel sum xz (fun _ => Iff.rfl)
  obtain ⟨w,sw⟩ := d.1.1 s
  have fixed := l.comm sum (uf_linear g d xy yx sw sum)
  obtain ⟨p,oo⟩ := uf_pair g d
  have all {i j : X} (ij : V i j) : SameRow Q i j :=
    uf_centred g p oo (fun h => h k sk) sw fixed ij
  intro t
  obtain ⟨u,ut⟩ := p.onto t
  have xt : Q x t ↔ Q z t := by
    have tx := (all ut x).symm.trans (d.2.2 ut xz)
    exact ⟨fun h => g.1 _ _ (tx.mp (g.1 _ _ h)),fun h => g.1 _ _ (tx.mpr (g.1 _ _ h))⟩
  exact (all xy t).symm.trans xt

/-- The opposite on the two ends of each incidence is the same
    intrinsic relation. The base may still have a stationary point. -/
theorem po_opposite (g : gr_base Q e o M) : po_map Q o := by
  obtain ⟨V,d,rev⟩ := po_neg_partner g
  refine ⟨⟨d.2.1,d.2.1,?_⟩,fun h => po_neg_symm g h⟩
  intro x y u v xu yv
  obtain ⟨t,xt⟩ := d.1.1 x
  exact (d.2.2 xt yv).trans (po_neg_equal g d xt (rev xt) xu v)

#print axioms po_neg_symm
#print axioms po_neg_parallel
#print axioms po_neg_partner
#print axioms po_neg_equal
#print axioms po_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
