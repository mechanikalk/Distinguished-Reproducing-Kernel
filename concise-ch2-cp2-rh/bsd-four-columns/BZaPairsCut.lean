import BZaPairsBase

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Extract the value at one specified label. At each prefix it is
    either zero or comes from a strictly earlier label. Thus the
    extraction uses the actual entries, even for a multivalued row. -/
theorem bza_pairs_cut (w : rw_marked Q e o f M D P) (x : X)
    (hc : rc_count Q e o c)
    (law : ∀ i a, rc_count Q e o i → Smaller Q e o i p → SameRow Q x i → F i a → Box Q e o a c)
    (read : BYzSum Q e o p F b) :
    ∃ u v, BYzSum Q e o p (fun i a => SameRow Q a o ∨ (¬ SameRow Q x i ∧ F i a)) u ∧
      Box Q e o v c ∧ IntrinsicSum Q u v b := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have he := count_one w
  let G := fun i a => SameRow Q a o ∨ (¬ SameRow Q x i ∧ F i a)
  have split : ∃ u v, BYzSum Q e o p G u ∧ Box Q e o v c ∧
      (SameRow Q v o ∨ Smaller Q e o x p) ∧ IntrinsicSum Q u v b := by
    refine read (fun n r => Within Q e o n p →
      ∃ u v, BYzSum Q e o n G u ∧ Box Q e o v c ∧
        (SameRow Q v o ∨ Smaller Q e o x n) ∧ IntrinsicSum Q u v r)
      ?_ ?_ (bo_inside w)
    · intro n r no ro _
      exact ⟨r,o,byz_start no ro,⟨o,rc_null am_refl,⟨c,hc,(zero c).1⟩,.inl am_refl⟩,
        .inl am_refl,(zero r).2⟩
    intro n m r t hn prev nm step mp
    obtain ⟨div,a,⟨i,im,entry⟩,ra⟩ :=
      step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hn nm) am_refl))
    obtain ⟨u,v,scan,box,early,uv⟩ := prev (within_trans w ⟨e,he,nm⟩ mp)
    rcases hs_row_cases w x i with xi|ne
    · have xn := am_trans xi (rc_injective w im nm am_refl)
      have vo := early.resolve_right (fun ⟨_,_,nd,xd⟩ =>
        nd (grp.cancel xd (zero x).2 (am_rev xn)))
      have hi := count_move w hn (rc_injective w nm im am_refl)
      have ip := bh_up w ⟨e,he,am_one_live w,im⟩ mp
      exact ⟨u,a,bo_next hn scan nm (.inl ⟨div,o,⟨i,im,.inl am_refl⟩,(zero u).2⟩),
        law i a hi ip xi entry,.inr ⟨e,he,am_one_live w,(ag_rows w xi am_refl am_refl).mpr im⟩,
        (ag_rows w (am_rev ((rc_add_zero w vo).mp uv)) am_refl am_refl).mp ra⟩
    obtain ⟨s,ua⟩ := grp.reversible.toProbeSum.total u a
    exact ⟨s,v,bo_next hn scan nm (.inl ⟨div,a,⟨i,im,.inr ⟨ne,entry⟩⟩,ua⟩),box,
      early.imp_right (fun xn => bh_up w xn ⟨e,he,nm⟩),bp_swap w uv ra ua⟩
  obtain ⟨u,v,scan,box,_,uv⟩ := split
  exact ⟨u,v,scan,box,uv⟩

theorem bza_pairs_one (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (x : X) (hc : rc_count Q e o c)
    (law : ∀ i a, rc_count Q e o i → Smaller Q e o i p → F i a →
      Box Q e o a c ∧ (¬ SameRow Q x i → SameRow Q a o))
    (read : BYzSum Q e o p F b) : Box Q e o b c := by
  obtain ⟨u,v,scan,box,uv⟩ :=
    bza_pairs_cut w x hc (fun i a hi ip _ ia => (law i a hi ip ia).1) read
  have uo : SameRow Q u o := by
    refine bza_pairs_blank w hp ?_ scan
    rintro i a hi ip (ao|⟨ne,hit⟩)
    · exact ao
    exact (law i a hi ip hit).2 ne
  exact bo_box w ((rc_add_zero w uo).mp (an_swap w uv)) box

#print axioms bza_pairs_cut
#print axioms bza_pairs_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
