import BYzSquareBase
import BYzMixBase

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

/-- Count all grid cells whose two squared coordinates differ by t.
    Division of the predecessor fixes the two coordinates. -/
theorem byz_mix_grid (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (sq : am_mul Q e o p p m) :
    ∃ C s i, BCvTable Q e o p m C (BYzDiff Q e o p t) ∧ CountRead Q e o C m s i := by
  let C := fun i => ∃ x y, BQCell Q e o p i x y ∧ BYzDiff Q e o p t x y
  have cell : ∀ i x y, BQCell Q e o p i x y → (C i ↔ BYzDiff Q e o p t x y) := by
    intro i x y xy
    refine ⟨?_,fun hit => ⟨x,y,xy,hit⟩⟩
    rintro ⟨u,v,uv,a,b,c,uu,vv,bt,ac⟩
    obtain ⟨ux,vy⟩ := bq_cell_unique w hp.1 uv xy am_refl
    exact ⟨a,b,c,am_move w uu ux ux am_refl,am_move w vv vy vy am_refl,bt,ac⟩
  have decide : ∀ i, rc_count Q e o i → C i ∨ ¬ C i := by
    intro i hi
    rcases rc_cases hi with io|⟨l,hl,li⟩
    · exact .inr (fun ⟨_,_,⟨_,xi,div⟩,_⟩ => roc_live w (residue_count w hp.1 div) xi io)
    obtain ⟨y,x,div⟩ := residue_exists w hl hp.1 hp.2.1
    obtain ⟨a,ha,xx⟩ := cd_mul w div.2.1 div.2.1
    obtain ⟨b,hb,yy⟩ := cd_mul w div.1 div.1
    obtain ⟨c,bt⟩ := (an_group w).reversible.toProbeSum.total b t
    obtain ⟨z,cz⟩ := (an_group w).reversible.onto c a
    have eq := (cell i x y ⟨l,li,div⟩).trans (byz_sq_iff w xx yy bt)
    have hz := bpo_diff w (.inl ha) (.inl (count_add w hb ht bt)) (an_swap w cz)
    rcases bcv_decide w hp hz with yes|no
    · exact .inl (eq.mpr ⟨z,cz,yes⟩)
    exact .inr (fun hit => no (bv_blank w (bv_diff w hp (bv_equal w hp am_refl)
      (eq.mp hit) cz ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2)))
  obtain ⟨s,i,read⟩ := count_read_exists (T:=C) w decide (count_mul w hp.1 hp.1 sq)
  exact ⟨C,s,i,fun i x y _ _ _ => cell i x y,read⟩

/-- Once the first square has label l, the difference condition
    says exactly that the second square has the same label. -/
theorem byz_mix_shift (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hy : rc_count Q e o y)
    (bd : IntrinsicSum Q b d a) (dt : BVAt Q e o p d t)
    (left : ∃ v, IntrinsicSum Q a l v ∧ BCvRoot Q e o p x v) :
    BYzDiff Q e o p t x y ↔ ∃ v, IntrinsicSum Q b l v ∧ BCvRoot Q e o p y v := by
  obtain ⟨v,av,r,xx,rv⟩ := left
  obtain ⟨s,_,yy⟩ := cd_mul w hy hy
  obtain ⟨h,st⟩ := (an_group w).reversible.toProbeSum.total s t
  obtain ⟨g,bl⟩ := (an_group w).reversible.toProbeSum.total b l
  have gd := bp_swap w bd av bl
  refine (byz_sq_iff w xx yy st).trans ?_
  constructor
  · intro rh
    have hv := byz_sq_chain w hp (byz_sq_rev w hp rh) rv
    exact ⟨g,bl,s,yy,bv_diff w hp (byz_sq_rev w hp dt) hv (an_swap w st) (an_swap w gd)⟩
  rintro ⟨g',bl',s',yy',sg⟩
  have gs := byz_sq_rev w hp (bcv_at_move w sg (am_congr w yy' yy am_refl am_refl)
    ((an_group w).single bl' bl))
  exact byz_sq_chain w hp rv (bv_add w hp gs dt gd st)

#print axioms byz_mix_grid
#print axioms byz_mix_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
