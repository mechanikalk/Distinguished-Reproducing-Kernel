import NativeCellBase

/-! One pencil misses a change in the transverse coordinate. Adjoining a single corner reading preserves the recovered incidence, including the constant-row criterion. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


def PivotTest (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  ∀ x y t, Radial Q e t → PossibleHit Q K x y t → RequiredHit Q K x y t

theorem one_insufficient (h : Replays Q e f o) :
    ∃ K, Subtable (Recorded Q e f) K ∧ Equivalent Q (KernelEdges K) ∧
      PivotTest Q e K ∧ ¬ CellTest Q K := by
  have p := h.spine
  have s := h.start
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,gd⟩ := p.incidence.make p.moves re re
  let K := fun x y z => Recorded Q e f x y z ∨ (x=o ∧ y=o ∧ z=d)
  have pivot : Subtable (Recorded Q e f) K := fun _ _ _ g => .inl g
  have row := seed_row p (generated_stable Q e f).seed
  have new : K o o d := .inr ⟨rfl,rfl,rfl⟩
  have unique {x y z w} (g : Recorded Q e f x y z) (k : Recorded Q e f x y w) : z=w := by
    obtain ⟨_,_,_,only⟩ := dual_value p s.from_contact ((commute_abelian p).mp s.2.1) true x y
    exact (only _ ((recorded_dual s _ _ _).mp g)).trans
      (only _ ((recorded_dual s _ _ _).mp k)).symm
  have constant {x z} (c : ConstantRow K x z) : ConstantRow (Recorded Q e f) x z := by
    intro y
    rcases c y with g|⟨xo,_,_⟩
    · exact g
    subst x
    rcases c e with g|⟨_,eo,_⟩
    · exact (unique g (row e)).symm ▸ row y
    · exact (p.unit (eo.symm ▸ p.origin)).elim
  refine ⟨K,pivot,?_,?_,?_⟩
  · intro x y
    refine (recorded_edges s x y).trans ⟨?_,?_⟩
    · rintro ⟨z,w,t,r⟩
      exact ⟨z,w,.inl t,fun v => .inl (r v)⟩
    rintro ⟨z,w,t,r⟩
    have c := constant r
    rcases t with g|⟨_,_,zd⟩
    · exact ⟨z,w,g,c⟩
    have incl := included_value p (padded_stable p)
    have zo : z=o := ((padded_constant s).mp (fun y => incl _ _ _ (c y))).1
    have go := p.row_zero (zero_axis p.origin)
    have dout : d=o := zd.symm.trans zo
    exact (p.unit (p.height go gd (fun _ => dout ▸ Iff.rfl) ▸ p.origin)).elim
  · rintro x y t rt ⟨z,k,hit⟩ w l
    rcases k with g|⟨xo,yo,zd⟩ <;> rcases l with j|⟨xo',yo',wd⟩
    · exact unique g j ▸ hit
    · subst x y w
      exact (gd.2.2.1 t rt).mp (unique g (row o) ▸ hit)
    · subst x y z
      exact (unique j (row o)).symm ▸ (gd.2.2.1 t rt).mpr hit
    · exact zd.trans wd.symm ▸ hit
  · intro test
    have same := cell_test_iff.mp test o o e d (pivot o o e (row o)) new
    exact p.unit (p.height (p.row_zero re) gd same ▸ p.origin)

#print axioms PivotTest
#print axioms one_insufficient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
