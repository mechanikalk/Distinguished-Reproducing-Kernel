import BZaPermScan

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- An input and a residue label of its affine image. -/
def BZaPermMap (Q : X → X → Prop) (e o p s d x y : X) : Prop :=
  ∃ r v, am_mul Q e o d x r ∧ IntrinsicSum Q s r v ∧ BVAt Q e o p v y

theorem bza_perm_src (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hs : Whole Q e o s) (hd : rc_count Q e o d) :
    BCvRange Q e o p (BZaPermMap Q e o p s d) := by
  have grp := an_group w
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,dx⟩ := cd_mul w hd hx
    obtain ⟨v,sr⟩ := grp.reversible.toProbeSum.total s r
    obtain ⟨y,hy,yp,vy⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) (whole_add w hs (.inl hr) sr) am_one_left
    exact ⟨y,hy,yp,r,v,dx,sr,vy⟩
  · rintro x y z hy hz yp zp ⟨r,v,dx,sr,vy⟩ ⟨t,a,dt,st,az⟩
    have tr := am_congr w dt dx am_refl am_refl
    have av := grp.single ((ag_rows w am_refl tr am_refl).mp st) sr
    exact bv_unique w hp hy hz yp zp vy (bcv_at_move w az av am_refl)
  rintro x y a b ⟨r,v,dx,sr,va⟩ xy ab
  exact ⟨r,v,am_move w dx am_refl xy am_refl,sr,bcv_at_move w va am_refl ab⟩

/-- Solve d x = y − s by the original reduction at p. Cancellation
    applies to the same multiplier and fixes the input below p. -/
theorem bza_perm_dst (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hs : Whole Q e o s) (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d) :
    BCvRange Q e o p (fun y x => BZaPermMap Q e o p s d x y) := by
  have grp := an_group w
  refine ⟨?_,?_,fun y z x a hit yz xa => (bza_perm_src w hp hs hd).2.2 x a y z hit xa yz⟩
  · intro y hy
    obtain ⟨q,sq⟩ := grp.reversible.onto s y
    have hq := bpo_diff w (.inl hy) hs (an_swap w sq)
    have nd : ¬ SameRow Q d o := fun do' => pd (cd_zero w hp.1 do')
    obtain ⟨k,kd⟩ := ap_divide w (cd_axis w hd) (am_star_axis w (whole_real w hq)) nd
    have dk := aq_comm w kd (cd_axis w hd)
    obtain ⟨x,hx,xp,kx⟩ := bv_reduce w hp hd pd hq dk
    obtain ⟨r,_,dx⟩ := cd_mul w hd hx
    obtain ⟨v,sr⟩ := grp.reversible.toProbeSum.total s r
    have qr := bv_mul w hp (.inl hd) (.inl hx) (bv_equal w hp am_refl) kx dk dx
    exact ⟨x,hx,xp,r,v,dx,sr,byz_sq_rev w hp (bv_add w hp (bv_equal w hp am_refl) qr sq sr)⟩
  rintro y x z hx hz xp zp ⟨r,v,dx,sr,vy⟩ ⟨t,a,dz,st,ay⟩
  have va := byz_sq_chain w hp vy (byz_sq_rev w hp ay)
  exact byz_sq_cancel w hp hd pd hx hz xp zp dx dz
    (bv_diff w hp (bv_equal w hp am_refl) va sr st)

theorem bza_perm_decide (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hs : Whole Q e o s) (hd : rc_count Q e o d) (hx : rc_count Q e o x)
    (hy : rc_count Q e o y) :
    BZaPermMap Q e o p s d x y ∨ ¬ BZaPermMap Q e o p s d x y := by
  have grp := an_group w
  obtain ⟨r,hr,dx⟩ := cd_mul w hd hx
  obtain ⟨v,sr⟩ := grp.reversible.toProbeSum.total s r
  obtain ⟨i,yi⟩ := grp.reversible.onto y v
  have hi := bpo_diff w (whole_add w hs (.inl hr) sr) (.inl hy) (an_swap w yi)
  rcases bcv_decide w hp hi with hit|miss
  · exact .inl ⟨r,v,dx,sr,i,yi,hit⟩
  refine .inr ?_
  rintro ⟨t,a,dt,st,ay⟩
  have tr := am_congr w dt dx am_refl am_refl
  have av := grp.single ((ag_rows w am_refl tr am_refl).mp st) sr
  exact miss (bv_blank w (bv_diff w hp (bv_equal w hp am_refl) (bcv_at_move w ay av am_refl)
    yi (grp.reversible.toProbeSum.zero (ra_origin w) y).2))

/-- A nonzero multiplier permutes every label of the prime scan.
    The original whole multiplier and offset may have either sign. -/
theorem bza_perm (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hs : Whole Q e o s) (ht : Whole Q e o t) (non : ¬ BVNull Q e o p t)
    (df : BYzData Q e o F) (dg : BYzData Q e o G)
    (law : ∀ x y a b r v, rc_count Q e o x → Smaller Q e o x p →
      rc_count Q e o y → Smaller Q e o y p → am_mul Q e o t x r →
      IntrinsicSum Q s r v → BVAt Q e o p v y → F x a → G y b → SameRow Q a b)
    (left : BYzSum Q e o p F u) (right : BYzSum Q e o p G v) : SameRow Q u v := by
  obtain ⟨d,hd,_,td⟩ := bv_reduce w hp (count_one w)
    (fun hit => bsp_avoid_unit w e p hp hit hit) ht am_one_left
  have pd : ¬ CountDvd Q e o p d := by
    intro div
    have hit := (bcv_null w hp (.inl hd)).mpr (bhc_signed div)
    exact non (bv_blank w (byz_sq_chain w hp td
      ⟨d,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1,hit⟩))
  refine bza_perm_matrix w hp.1 (bza_perm_src w hp hs hd) (bza_perm_dst w hp hs hd pd)
    (fun _ _ hx hy => bza_perm_decide w hp hs hd hx hy) df dg ?_ left right
  rintro x y a b hx xp hy yp ⟨z,i,dx,sz,iy⟩ xa yb
  obtain ⟨r,tx,_⟩ := am_total w (am_star_axis w (whole_real w ht)) x
  obtain ⟨j,sr⟩ := (an_group w).reversible.toProbeSum.total s r
  have rz := bv_mul w hp (.inl hd) (.inl hx) td (bv_equal w hp am_refl) tx dx
  have ji := bv_add w hp (bv_equal w hp am_refl) rz sr sz
  exact law x y a b r j hx xp hy yp tx sr (byz_sq_chain w hp ji iy) xa yb

#print axioms BZaPermMap
#print axioms bza_perm_src
#print axioms bza_perm_dst
#print axioms bza_perm_decide
#print axioms bza_perm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
