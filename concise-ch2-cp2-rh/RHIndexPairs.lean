import RHIndexProduct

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X} {Y : ι → ι → X → Prop}

/-- Insert a fresh index and pair it exactly once with each old index.
    The sum of all unordered pairs has no diagonal terms. -/
def PairFold (Q : X → X → Prop) (o : X) {ι : Type} (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) (Y : ι → ι → X → Prop) (s : X) :=
  ∀ C : (ι → Prop) → ((ι → X → Prop) → X → Prop) → X → Prop,
    C (fun _ => False) (fun _ x => x = o) o →
    (∀ S F i a b c, C S F a → ¬ S i → F (fun j => Y j i) b → IntrinsicSum Q a b c →
      C (fun j => S j ∨ j = i) (SumNext Q F i) c) → C I H s

theorem pair_fold_total (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (total : ∀ i j, I i → I j → ∃ x, Y i j x) : ∃ s, PairFold Q o I H Y s := by
  refine sum (fun S F => IndexSum Q o S F ∧
    ((∀ i j, S i → S j → ∃ x, Y i j x) → ∃ a, PairFold Q o S F Y a)) ?_ ?_ |>.2 total
  · exact ⟨index_empty,fun _ => ⟨o,fun _ start _ => start⟩⟩
  intro S F i prev fresh
  refine ⟨index_next prev.1 fresh,?_⟩
  intro all
  obtain ⟨a,ha⟩ := prev.2 (fun j k hj hk => all j k (.inl hj) (.inl hk))
  obtain ⟨b,hb⟩ := index_total (u':=fun j => Y j i) w prev.1
    (fun j hj => all j i (.inl hj) (.inr rfl))
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨c,fun C start step => step S F i a b c (ha C start step) fresh hb ab⟩

/-- Counting the ordered pairs doubles a symmetric, zero-diagonal sum.
    There is no ordering or equality decision on the labels. -/
theorem pair_fold_double (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pair : PairFold Q o I H Y s) (sw : ∀ i j z, I i → I j → Y i j z → Y j i z)
    (diag : ∀ i, I i → Y i i o) (ss : IntrinsicSum Q s s t) :
    H (fun i => H (Y i)) t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine pair (fun S F a => IndexSum Q o S F ∧
    ((∀ i j z, S i → S j → Y i j z → Y j i z) → (∀ i, S i → Y i i o) →
      ∀ t, IntrinsicSum Q a a t → F (fun i => F (Y i)) t)) ?_ ?_ |>.2 sw diag t ss
  · exact ⟨index_empty,fun _ _ _ h => pin (rw_exact pin (am_null w))
      ((an_group w).single h (zero o).1)⟩
  intro S F i a b c prev fresh hb ab
  refine ⟨index_next prev.1 fresh,?_⟩
  intro flip empty t cc
  obtain ⟨d,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨l,db⟩ := (an_group w).reversible.toProbeSum.total d b
  have old := prev.2 (fun j k z hj hk => flip j k z (.inl hj) (.inl hk))
    (fun j hj => empty j (.inl hj)) d aa
  have other : F (Y i) b := index_map prev.1 hb (fun j z hj => flip j i z (.inl hj) (.inr rfl))
  have ac := az_rotate w aa ab db
  exact ⟨l,b,index_add w pin prev.1 old hb db,⟨b,o,other,empty i (.inr rfl),(zero b).2⟩,
    defect_assoc w (an_swap w ac) ab cc⟩

#print axioms PairFold
#print axioms pair_fold_total
#print axioms pair_fold_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
