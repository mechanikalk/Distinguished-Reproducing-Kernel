import RHDeletionLaws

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

/-- The two squared norms are measured in inverse directions. -/
def ReciprocalRead (Q : X → X → Prop) (e o a s : X) : Prop :=
  ∃ b x y, am_mul Q e o a b e ∧ NormAt Q e o a x ∧ NormAt Q e o b y ∧ IntrinsicSum Q x y s

theorem reciprocal_live (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) : ¬ SameRow Q a o :=
  fun z => am_one_live w ((am_zero w ab).mpr (.inl z))

theorem reciprocal_swap (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) (cd : am_mul Q e o c d e) :
    SameRow Q a c ↔ SameRow Q b d := by
  have one : ∀ {x y i j}, am_mul Q e o x y e → am_mul Q e o i j e →
      SameRow Q x i → SameRow Q y j := by
    intro x y i j xy ij xi
    exact (am_cancel w (reciprocal_live w ij)
      (am_move w xy xi am_refl am_refl) ij).mpr am_refl
  exact ⟨one ab cd,one (am_reverse w ab) (am_reverse w cd)⟩

/-- Every reading has a unique value, invariant under inversion. -/
theorem reciprocal_read (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) :
    ∃ b x y s, am_mul Q e o a b e ∧ NormAt Q e o a x ∧ NormAt Q e o b y ∧
      am_mul Q e o x y e ∧ IntrinsicSum Q x y s ∧
      (∀ t, ReciprocalRead Q e o a t ↔ t=s) ∧ (∀ t, ReciprocalRead Q e o b t ↔ t=s) := by
  obtain ⟨b,rb,_,_,ab,_,_,_⟩ := am_inverse w ra na
  obtain ⟨x,ax⟩ := scalar_norm w ra
  obtain ⟨y,by'⟩ := scalar_norm w rb
  obtain ⟨s,rs,xy,_⟩ := ah_sum w (norm_pair_axis w ax).1 (norm_pair_axis w by').1
  have exact' : ∀ {u v i j}, am_mul Q e o u v e → NormAt Q e o u i → NormAt Q e o v j →
      IntrinsicSum Q i j s → ∀ t, ReciprocalRead Q e o u t ↔ t=s := by
    intro u v i j uv ui vj sum t
    constructor
    · rintro ⟨d,k,l,ud,uk,dl,kl⟩
      have dv := pin (rw_exact pin (ad_axis w (am_reverse w uv)))
        ((reciprocal_swap w ud uv).mp am_refl)
      subst d
      exact pin (rw_exact pin rs) ((an_group w).single
        ((ag_rows w (norm_unique w uk ui) (norm_unique w dl vj) am_refl).mp kl) sum)
    rintro rfl
    exact ⟨v,i,j,uv,ui,vj,sum⟩
  exact ⟨b,x,y,s,ab,ax,by',norm_mul w ax by' ab ⟨e,am_star_one,am_one_left⟩,xy,
    exact' ab ax by' xy,exact' (am_reverse w ab) by' ax (an_swap w xy)⟩

/-- Equal sums of two reciprocal pairs mean either a match or a swap. -/
theorem reciprocal_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ab : am_mul Q e o a b e) (cd : am_mul Q e o c d e)
    (asum : IntrinsicSum Q a b s) (csum : IntrinsicSum Q c d t) :
    SameRow Q s t ↔ SameRow Q a c ∨ SameRow Q a d := by
  have rt := an_sum_axis w (ad_axis w cd) (ad_axis w (am_reverse w cd)) csum
  constructor
  · intro eq
    rcases sum_product_fibre w pin rt ((ag_rows w am_refl am_refl eq).mp asum)
      csum ab (am_reverse w cd) with h|h
    · subst a
      exact .inl am_refl
    subst a
    exact .inr am_refl
  rintro (ac|ad)
  · exact (an_group w).single
      ((ag_rows w ac ((reciprocal_swap w ab cd).mp ac) am_refl).mp asum) csum
  exact (an_group w).single
    ((ag_rows w ad ((reciprocal_swap w ab (am_reverse w cd)).mp ad) am_refl).mp asum)
    (an_swap w csum)

/-- Comparing a real reading against the fixed unit on the compact
    table is injective by the recovered real cubic law. -/
theorem real_read_label (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ss : am_star Q e o s s) (tt : am_star Q e o t t) :
    (∃ v, K s e v ∧ K t e v) ↔ SameRow Q s t := by
  have se := ap_scalar w (am_star_axis w ss)
  have te := ap_scalar w (am_star_axis w tt)
  constructor
  · rintro ⟨v,sv,tv⟩
    obtain ⟨_,a,h⟩ := (k' _ _ _).mp sv
    obtain ⟨_,b,g⟩ := (k' _ _ _).mp tv
    exact hs_fixed_shift w ss tt (hs_shift_move w h (ap_unique w a se) am_refl)
      (hs_shift_move w g (ap_unique w b te) am_refl)
  intro st
  obtain ⟨v,⟨_,p,h⟩,_⟩ := (ac_total w s e).1
  exact ⟨v,(k' _ _ _).mpr ⟨_,p,h⟩,(k' _ _ _).mpr ⟨_,ap_compat w p st am_refl am_refl,h⟩⟩

#print axioms reciprocal_live
#print axioms reciprocal_swap
#print axioms reciprocal_read
#print axioms reciprocal_fibre
#print axioms real_read_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
