import RHReadPair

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
variable {A B C E F G H I J S T U V W Y Z : X}

/-- Multiplying reciprocal pairs along either diagonal gives another
    reciprocal pair. The two diagonals exhaust the distributive product. -/
theorem reciprocal_products (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) (cd : am_mul Q e o c d e)
    (ac : am_mul Q e o a c g) (bd : am_mul Q e o b d h)
    (ad : am_mul Q e o a d i) (bc : am_mul Q e o b c j)
    (asum : IntrinsicSum Q a b s) (csum : IntrinsicSum Q c d t)
    (gh : IntrinsicSum Q g h u) (ij : IntrinsicSum Q i j v) (st : am_mul Q e o s t z) :
    am_mul Q e o g h e ∧ am_mul Q e o i j e ∧ IntrinsicSum Q u v z := by
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w ab) t
  obtain ⟨_,bt,_⟩ := am_total w (ad_axis w bd) t
  exact ⟨aq_quad w ab cd ac bd am_one_left,aq_quad w ab (am_reverse w cd) ad bc am_one_left,
    raq_medial w (ag_distrib w csum ac ad at') (ag_distrib w (an_swap w csum) bd bc bt)
      gh ij (ad_right w (an_group w) asum at' bt st)⟩

theorem reciprocal_unit (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) (cb : am_mul Q e o c b x) :
    SameRow Q c a ↔ SameRow Q x e :=
  am_cancel w (reciprocal_live w (am_reverse w ab))
    (aq_comm w cb (ad_axis w (am_reverse w ab))) (am_reverse w ab)

/-- A nonnegative self-inverse is the unit. -/
theorem reciprocal_fixed (w : rw_marked Q e o f M D P)
    (pa : ro_real_square Q e o a) (ab : am_mul Q e o a b e) :
    SameRow Q a b ↔ SameRow Q a e := by
  constructor
  · intro h
    have aa := am_move w ab am_refl (am_rev h) am_refl
    exact (rr_square_split w aa am_one_left).resolve_right
      (fun neg => am_one_live w (ro_proper w pa (ro_unit w).1 neg).2)
  intro ae
  exact am_trans ae (am_rev ((reciprocal_swap w ab am_one_left).mp ae))

/-- Equal readings at the two factors detect return in at least one
    composite pairing. Equal composite readings detect return at
    at least one factor. Neither result requires a logarithm. -/
theorem reciprocal_cross (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pa : ro_real_square Q e o a) (pc : ro_real_square Q e o c)
    (ab : am_mul Q e o a b e) (cd : am_mul Q e o c d e)
    (ac : am_mul Q e o a c g) (bd : am_mul Q e o b d h)
    (ad : am_mul Q e o a d i) (bc : am_mul Q e o b c j)
    (asum : IntrinsicSum Q a b s) (csum : IntrinsicSum Q c d t)
    (gh : IntrinsicSum Q g h u) (ij : IntrinsicSum Q i j v) :
    (SameRow Q s t ↔ SameRow Q g e ∨ SameRow Q i e) ∧
    (SameRow Q u v ↔ SameRow Q a e ∨ SameRow Q c e) := by
  have gh' := aq_quad w ab cd ac bd am_one_left
  have ij' := aq_quad w ab (am_reverse w cd) ad bc am_one_left
  have rc := ad_axis w cd
  have gi := am_cancel w (reciprocal_live w ab) ac ad
  have gj := am_cancel w (reciprocal_live w cd) (aq_comm w ac rc) (aq_comm w bc rc)
  have ae := gj.symm.trans (reciprocal_fixed w pa ab)
  have ce := gi.symm.trans (reciprocal_fixed w pc cd)
  have ge := reciprocal_unit w (am_reverse w cd) ac
  have ie := reciprocal_unit w cd ad
  refine ⟨(reciprocal_fibre w pin ab cd asum csum).trans ?_,
    (reciprocal_fibre w pin gh' ij' gh ij).trans ?_⟩
  · exact ⟨fun h => h.elim (fun z => .inr (ie.mp z)) (fun z => .inl (ge.mp z)),
      fun h => h.elim (fun z => .inr (ge.mpr z)) (fun z => .inl (ie.mpr z))⟩
  exact ⟨fun h => h.elim (fun z => .inr (ce.mp z)) (fun z => .inl (ae.mp z)),
    fun h => h.elim (fun z => .inr (ae.mpr z)) (fun z => .inl (ce.mpr z))⟩

/-- Equal readings on the two factors and their product force
    both returns. The remaining nontrivial case gives a real cube
    equal to the cube of the unit. -/
theorem reciprocal_cubic (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sa : am_star Q e o a a) (ab : am_mul Q e o a b e) (cd : am_mul Q e o c d e)
    (ac : am_mul Q e o a c g) (bd : am_mul Q e o b d h)
    (asum : IntrinsicSum Q a b s) (csum : IntrinsicSum Q c d t) (gh : IntrinsicSum Q g h u) :
    (SameRow Q s t ∧ SameRow Q s u) ↔ SameRow Q a e ∧ SameRow Q c e := by
  have prod := aq_quad w ab cd ac bd am_one_left
  have first := reciprocal_fibre w pin ab cd asum csum
  have second := reciprocal_fibre w pin ab prod asum gh
  constructor
  · rintro ⟨st,su⟩
    rcases first.mp st with eq|flip
    · have aa := am_move w ac am_refl (am_rev eq) am_refl
      have ae : SameRow Q a e := by
        rcases second.mp su with ag|ah
        · exact (am_cancel w (reciprocal_live w ab) aa (am_one_right w (ad_axis w ab))).mpr
            (am_rev ag)
        exact hs_real_cube w sa am_star_one ⟨g,aa,am_move w (am_reverse w prod) (am_rev ah) am_refl am_refl⟩
          ⟨e,am_one_left,am_one_left⟩
      exact ⟨ae,am_trans (am_rev eq) ae⟩
    have ge := (reciprocal_unit w (am_reverse w cd) ac).mp flip
    have he := (reciprocal_swap w prod am_one_left).mp ge
    have ae := (second.mp su).elim (fun z => am_trans z ge) (fun z => am_trans z he)
    exact ⟨ae,(reciprocal_swap w cd am_one_left).mpr (am_trans (am_rev flip) ae)⟩
  rintro ⟨ae,ce⟩
  have ge := am_congr w ac am_one_left ae ce
  exact ⟨first.mpr (.inl (am_trans ae (am_rev ce))),second.mpr (.inl (am_trans ae (am_rev ge)))⟩

#print axioms reciprocal_products
#print axioms reciprocal_unit
#print axioms reciprocal_fixed
#print axioms reciprocal_cross
#print axioms reciprocal_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
