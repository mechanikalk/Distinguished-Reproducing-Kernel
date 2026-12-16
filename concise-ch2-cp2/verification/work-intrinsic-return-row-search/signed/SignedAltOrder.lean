import SignedAltBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Agreement at any one live row determines the first leg on
    all rows. Expand one set of names to compare equal outputs. -/
theorem hs_alt_agree (s : hs_local_plane Q e o f R)
    (nx : ¬ Origin Q x) (h : sc_pair Q H G) (p : sc_pair Q A B)
    (xi : H x i) (xj : A x j) (ij : SameRow Q i j)
    (yu : H y u) (yv : A y v) : SameRow Q u v := by
  obtain ⟨l,T,d⟩ := hs_local_any s nx
  obtain ⟨U,m,sat⟩ := ge_saturate h
  have eq := hs_pair_faithful s.1 d.2.2.2.2.2.2.2 (fun all => d.2.2.2.2.1 (all l))
    m p (sat _ _ _ xi ij) xj
  exact eq.1 (sat _ _ _ yu (fun _ => Iff.rfl)) yv

/-- A single occupied position detects the two orders. Lift its
    second input through the two actions. Moving the composite
    across the test gives one order, moving each factor gives the
    other. Both images thus touch the same column on a single ray. -/
theorem hs_alt_order (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (sec : hs_sections Q S) (hit : S x y) : hs_pair_order Q := by
  have nx : ¬ Origin Q x := fun z => sec.2.2 x y (hs_col_blank z y) hit
  intro H G A B k a b c d h p ka ab kc cd
  obtain ⟨u,xu⟩ := h.1.1 x
  obtain ⟨v,uv⟩ := p.1.1 u
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ij⟩ := h.1.1 i
  obtain ⟨t,ty⟩ := p.1.2.1 y
  obtain ⟨z,zt⟩ := h.1.2.1 t
  have left := sc_join h p
  have right := sc_join p h
  have xv : Chain H A x v := ⟨u,xu,uv⟩
  have xj : Chain A H x j := ⟨i,xi,ij⟩
  have vz : S v z := (hs_alt_balance s hom sec left xv ⟨t,zt,ty⟩).mpr hit
  have jz := (hs_alt_balance s hom sec h ij zt).mpr ((hs_alt_balance s hom sec p xi ty).mpr hit)
  obtain ⟨q,col⟩ := sec.1 z
  have vj := hs_col_join s nx (total_aligned_flip (left.1.aligned xv)) (right.1.aligned xj)
  have row := ge_touch vj ((col v).mp vz) ((col j).mp jz)
  exact hs_alt_agree s nx left right xv xj row ⟨a,ka,ab⟩ ⟨c,kc,cd⟩

#print axioms hs_alt_agree
#print axioms hs_alt_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
