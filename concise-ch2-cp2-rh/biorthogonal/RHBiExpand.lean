import RHBiSum


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- The sum of a single nonzero entry. Use freshness at every insertion. -/
theorem bi_spike (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (hi : I α)
    {R : ι → X → Prop} (entry : R α x) (zero : ∀ i, I i → i ≠ α → R i o) : H R x := by
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine sum (fun S F => IndexSum Q o S F ∧ (S α → (∀ i, S i → i ≠ α → R i o) → F R x))
    ⟨index_empty,fun h => h.elim⟩ ?_ |>.2 hi zero
  intro S F i ih fresh
  refine ⟨index_next ih.1 fresh,?_⟩
  rintro (old|rfl) all
  · exact ⟨x,o,ih.2 old (fun j hj => all j (.inl hj)),
      all i (.inr rfl) (fun eq => fresh (eq.symm ▸ old)),(z x).2⟩
  refine ⟨o,x,index_map ih.1 (index_zero w ih.1) ?_,entry,(z x).1⟩
  rintro j _ hj rfl
  exact all j (.inl hj) (fun eq => fresh (eq ▸ hj))

/-- One coordinate in the expansion of a vector in the original frame.
    The coefficient is the reading against its dual vector. -/
def BiTerm (Q : X → X → Prop) (e o : X) (sign : Bool) (I : ι → Prop)
    (Y : ι → X × X) (A : X × X) (i : ι) (x y : X) :=
  ∃ B k, BiDual Q e o sign I Y i B ∧ hs_form Q e o sign A B k ∧ am_mul Q e o k x y

theorem bi_expand (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (ha : PacketSpan Q e o I Y A)
    (coord : X × X → X)
    (zero : coord (o,o) = o)
    (scale : ∀ B C k, hs_smul Q e o k B C → am_mul Q e o k (coord B) (coord C))
    (add : ∀ B C U : X × X, IntrinsicSum Q B.1 C.1 U.1 →
      IntrinsicSum Q B.2 C.2 U.2 → IntrinsicSum Q (coord B) (coord C) (coord U))
    (move : ∀ B C : X × X, SameRow Q B.1 C.1 → SameRow Q B.2 C.2 →
      SameRow Q (coord B) (coord C)) :
    H (fun i => BiTerm Q e o sign I Y A i (coord (Y i))) (coord A) := by
  refine ha (fun U => H (fun i => BiTerm Q e o sign I Y U i (coord (Y i))) (coord U))
    ?_ ?_ ?_ ?_ ?_
  · change H (fun i => BiTerm Q e o sign I Y (o,o) i (coord (Y i))) (coord (o,o))
    rw [zero]
    refine index_map sum (index_zero w sum) ?_
    intro j v hj ev
    subst v
    obtain ⟨B,b⟩ := total j hj
    exact ⟨B,o,b,hs_first w (hs_swap w b.2.1 am_star_one) am_zero_left am_zero_left am_zero_left,
      am_zero_left⟩
  · intro i h
    obtain ⟨B,b⟩ := total i h
    refine bi_spike w sum h ⟨B,e,b,hs_swap w b.2.1 am_star_one,am_one_left⟩ ?_
    intro j hj ne
    obtain ⟨C,c⟩ := total j hj
    exact ⟨C,o,c,hs_swap w (c.2.2 i h (Ne.symm ne)) am_star_zero,am_zero_left⟩
  · intro B C k prev m
    refine bi_sum_scale w sum hi prev (scale B C k m) ?_
    rintro j _ _ _ ⟨Z,a,u,read,mul⟩ t
    obtain ⟨d,kd,_⟩ := am_total w (ad_axis w t) a
    obtain ⟨_,p,_⟩ := am_total w (am_closed w kd (hs_axis w read)) (coord (Y j))
    exact ⟨Z,d,u,hs_first w read m.1 m.2 kd,
      am_move w p am_refl am_refl (am_assoc w kd mul p t)⟩
  · intro B C U h g s t
    refine index_map sum (bi_sum_add w sum hi h g (add B C U s t)) ?_
    rintro j _ hj ⟨_,_,⟨V,a,v,r,p⟩,⟨W,b,u,l,q⟩,plus⟩
    obtain ⟨x,y⟩ := bi_unique w sum ry nr hj u v
    obtain ⟨d,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    obtain ⟨_,k,_⟩ := am_total w (an_sum_axis w (ad_axis w p) (ad_axis w q) ab) (coord (Y j))
    exact ⟨V,d,v,hs_add w r (hs_move w l am_refl am_refl x y) s t ab,
      am_move w k am_refl am_refl ((an_group w).single (ad_right w (an_group w) ab p q k) plus)⟩
  intro B C h s t
  refine bi_relabel w sum hi h ?_ (move B C s t)
  rintro j _ _ ⟨U,k,u,r,m⟩
  exact ⟨U,k,u,hs_move w r s t am_refl am_refl,m⟩

#print axioms bi_spike
#print axioms BiTerm
#print axioms bi_expand
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
