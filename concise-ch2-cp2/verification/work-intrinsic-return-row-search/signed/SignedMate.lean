import SignedConstant

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}

/-- One operation on a single table. Read its incidence, find a
    constant output and an origin, reverse the first point, and take
    the reciprocal extended by zero. No polarity tag is required. -/
def hs_mate (K : X → X → X → Prop) (x y z : X) :=
  ∃ i j v t, ConstantRow K j i ∧ IntrinsicSum (Links K) x v j ∧
    K v y t ∧ ac_recip (Links K) i j t z

theorem hs_mate_cell (w : rw_marked (Links K) e o f M D P)
    (marks : ∀ j i, ConstantRow K j i ↔ SameRow (Links K) j o ∧ SameRow (Links K) e i) :
    hs_mate K x y z ↔ ∃ v t, IntrinsicSum (Links K) x v o ∧ K v y t ∧
      ac_recip (Links K) e o t z := by
  constructor
  · rintro ⟨i,j,v,t,c,xv,vy,tz⟩
    obtain ⟨jo,ei⟩ := (marks j i).mp c
    exact ⟨v,t,(ag_rows w am_refl am_refl jo).mp xv,vy,
      hs_rebase_recip w (am_rev ei) jo tz⟩
  rintro ⟨v,t,xv,vy,tz⟩
  exact ⟨e,o,v,t,(marks o e).mpr ⟨am_refl,am_refl⟩,xv,vy,tz⟩

theorem hs_negate_pair (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) (ab : IntrinsicSum Q a b o)
    (xy : ap_value Q e o x y a) : ap_value Q e o v y b := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  exact ap_linear w xy ((an_left w en).mpr xv) ((an_left w en).mpr ab)

/-- At opposite first arguments the cubed output and the reciprocal
    output are reciprocal rows, including when both vanish. -/
theorem hs_opposite_cells (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) :
    ac_partner Q e o x y z ↔ ∃ t, ac_compact Q e o v y t ∧ ac_recip Q e o t z := by
  constructor
  · rintro ⟨a,b,t,xy,ab,s,r⟩
    exact ⟨t,⟨b,hs_negate_pair w xv ab xy,s⟩,r⟩
  rintro ⟨t,⟨b,vy,s⟩,r⟩
  obtain ⟨a,ba,_⟩ := (an_group w).inverse b
  exact ⟨a,b,t,hs_negate_pair w (an_swap w xv) ba vy,an_swap w ba,s,r⟩

theorem hs_opposite_back (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) :
    ac_compact Q e o x y z ↔ ∃ t, ac_partner Q e o v y t ∧ ac_recip Q e o t z := by
  constructor
  · intro h
    obtain ⟨a,p,s⟩ := h
    obtain ⟨_,r,axis⟩ := ac_shift_total w p.1
    have rz := am_along axis (ac_shift_unique w r s am_refl)
    obtain ⟨t,zt⟩ := ac_recip_total w rz
    exact ⟨t,(hs_opposite_cells w (an_swap w xv)).mpr ⟨z,⟨a,p,s⟩,zt⟩,hs_inverse_flip w zt⟩
  rintro ⟨t,h,tz⟩
  obtain ⟨c,⟨a,p,s⟩,ct⟩ := (hs_opposite_cells w (an_swap w xv)).mp h
  have cz := ac_recip_unique w (hs_inverse_flip w ct) tz am_refl
  exact ⟨a,p,hs_shift_move w s am_refl cz⟩

theorem hs_compact_mate (w : rw_marked (Links K) e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z) :
    hs_mate K x y z ↔ ac_partner (Links K) e o x y z := by
  refine (hs_mate_cell w (fun _ _ =>
    (hs_constant_cells w first (L := ac_partner (Links K) e o) (fun _ _ _ => Iff.rfl)).1)).trans ?_
  constructor
  · rintro ⟨v,t,xv,h,r⟩
    exact (hs_opposite_cells w xv).mpr ⟨t,(first _ _ _).mp h,r⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,k,r⟩ := (hs_opposite_cells w xv).mp h
  exact ⟨v,t,xv,(first _ _ _).mpr k,r⟩

theorem hs_partner_mate (w : rw_marked (Links L) e o f M D P)
    (second : ∀ x y z, L x y z ↔ ac_partner (Links L) e o x y z) :
    hs_mate L x y z ↔ ac_compact (Links L) e o x y z := by
  refine (hs_mate_cell w (fun _ _ =>
    (hs_constant_cells w (K := ac_compact (Links L) e o) (fun _ _ _ => Iff.rfl) second).2)).trans ?_
  constructor
  · rintro ⟨v,t,xv,h,r⟩
    exact (hs_opposite_back w xv).mpr ⟨t,(second _ _ _).mp h,r⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,l,r⟩ := (hs_opposite_back w xv).mp h
  exact ⟨v,t,xv,(second _ _ _).mpr l,r⟩

theorem hs_mates (sol : rax_solution Q e K L) :
    (∀ x y z, hs_mate K x y z ↔ L x y z) ∧ (∀ x y z, hs_mate L x y z ↔ K x y z) := by
  obtain ⟨h,g⟩ := hs_both_inputs sol
  constructor
  · obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp h)
    exact fun x y z => (hs_compact_mate w k).trans (l x y z).symm
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp g)
  exact fun x y z => (hs_partner_mate w l).trans (k x y z).symm

theorem hs_replace_tables {U V : X → X → X → Prop} (sol : rax_solution Q e K L)
    (k : ∀ x y z, U x y z ↔ K x y z) (l : ∀ x y z, V x y z ↔ L x y z) :
    rax_solution Q e U V := by
  obtain ⟨o,f,M,D,P,w,h,g⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun x y z => (k x y z).trans (h x y z),fun x y z => (l x y z).trans (g x y z)⟩)

theorem hs_mate_return (sol : rax_solution Q e K L) :
    rax_solution (Links K) e K (hs_mate K) ∧ rax_solution (Links L) e (hs_mate L) L := by
  obtain ⟨a,b⟩ := hs_both_inputs sol
  obtain ⟨h,g⟩ := hs_mates sol
  exact ⟨hs_replace_tables a (fun _ _ _ => Iff.rfl) h,hs_replace_tables b g (fun _ _ _ => Iff.rfl)⟩

theorem hs_mate_twice (sol : rax_solution Q e K L) :
    (∀ x y z, hs_mate (hs_mate K) x y z ↔ K x y z) ∧
    (∀ x y z, hs_mate (hs_mate L) x y z ↔ L x y z) :=
  ⟨(hs_mates (hs_mate_return sol).1).2,(hs_mates (hs_mate_return sol).2).1⟩

#print axioms hs_mate
#print axioms hs_mate_cell
#print axioms hs_negate_pair
#print axioms hs_opposite_cells
#print axioms hs_opposite_back
#print axioms hs_compact_mate
#print axioms hs_partner_mate
#print axioms hs_mates
#print axioms hs_replace_tables
#print axioms hs_mate_return
#print axioms hs_mate_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
