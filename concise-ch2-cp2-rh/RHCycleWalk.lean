import RHCycleEdge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- Test exactly the edges visited, using the same word evaluated at
    unit labels on a binary relation. Unvisited chords are unrestricted. -/
def Visits (e : X) {ι : Type} (F : (ι → ι → X → Prop) → X → Prop)
    (D : ι → ι → Prop) :=
  ∃ x, F (fun i j a => D i j ∧ a = e) x

def CycleProduct (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (A : ι → X × X) (F : (ι → ι → X → Prop) → X → Prop) :=
  F (fun i j => CycleEdge Q e o sign (A i) (A j))

theorem cycle_domain (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α β F)
    (ha : ∀ i, Aligned Q e (A i).1) :
    (∃ x, CycleProduct Q e o sign A F x) ↔
      Visits e F (fun i j => ¬ hs_form Q e o sign (A i) (A i) o ∧
        ¬ hs_form Q e o sign (A i) (A j) o) := by
  let E := fun i j => CycleEdge Q e o sign (A i) (A j)
  let D := fun i j a => (¬ hs_form Q e o sign (A i) (A i) o ∧
    ¬ hs_form Q e o sign (A i) (A j) o) ∧ a = e
  have eq := fun i j => cycle_edge_domain w (sign:=sign) (A₁:=A i) (A₂:=A j) (ha i) (ha j)
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨y,g,_⟩ := word_lift (U:=E) (V:=D) w path
      (fun i j a ha => ⟨e,⟨(eq i j).mp ⟨a,ha⟩,rfl⟩,am_unit⟩) h
    exact ⟨y,g⟩
  rintro ⟨x,h⟩
  have step : ∀ i j a, D i j a → ∃ b, E i j b ∧ Aligned Q e b := by
    intro i j a hd
    obtain ⟨b,hb⟩ := (eq i j).mpr hd.1
    exact ⟨b,hb,(cycle_edge_live w hb).1⟩
  obtain ⟨y,g,_⟩ := word_lift w path step h
  exact ⟨y,g⟩

theorem cycle_live (w : rw_marked Q e o f M D P) (path : EdgeWord Q e o α β F)
    (h : CycleProduct Q e o sign A F x) : Aligned Q e x ∧ ¬ SameRow Q x o :=
  word_product path (fun a => Aligned Q e a ∧ ¬ SameRow Q a o)
    (fun _ _ _ => cycle_edge_live w)
    (fun _ _ _ ha hb p => ⟨am_closed w p hb.1,aq_live w p ha.2 hb.2⟩) h

theorem cycle_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α β F) (h : CycleProduct Q e o sign A F x)
    (g : CycleProduct Q e o sign A F y) : x = y :=
  pin (rw_exact pin (cycle_live w path g).1)
    (word_single (U:=fun i j => CycleEdge Q e o sign (A i) (A j)) w path
      (fun _ _ _ _ => cycle_edge_single w) h g)

theorem cycle_reverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (path : EdgeWord Q e o α β F) (law : hs_reversal Q e o sign R)
    (related : ∀ i, R (A i) (B i)) (xy : am_star Q e o x y) :
    CycleProduct Q e o sign A F x ↔ CycleProduct Q e o sign B F y := by
  have step {S : (X × X) → (X × X) → Prop} {C D : ι → X × X} {p q : X}
      (l : hs_reversal Q e o sign S) (r : ∀ i, S (C i) (D i)) (pq : am_star Q e o p q)
      (h : CycleProduct Q e o sign C F p) : CycleProduct Q e o sign D F q := by
    obtain ⟨v,hv,pv⟩ := word_adjoint (U:=fun i j => CycleEdge Q e o sign (C i) (C j))
      (V:=fun i j => CycleEdge Q e o sign (D i) (D j)) w path
      (fun i j _ => cycle_edge_reverse w l (r i) (r j)) h
    have eq : v = q := pin (rw_exact pin (am_star_axis w (am_star_rev w pq)))
      (am_star_congr w pv pq am_refl)
    cases eq
    exact hv
  have back : hs_reversal Q e o sign (fun b a => R a b) :=
    fun one two r => (law two one r).symm
  exact ⟨step law related xy,step back related (am_star_rev w xy)⟩

#print axioms Visits
#print axioms CycleProduct
#print axioms cycle_domain
#print axioms cycle_live
#print axioms cycle_unique
#print axioms cycle_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
