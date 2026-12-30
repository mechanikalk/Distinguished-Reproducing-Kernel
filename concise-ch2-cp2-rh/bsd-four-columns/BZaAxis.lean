import BZaProduct
import BZaValue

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

/-- When the linear term is zero at this prime, deleting it gives
    the same mask residue. The original retained prime therefore
    survives in the zero-linear equation as well. -/
theorem bza_axis_mask (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h)
    (null : BVNull Q e o p A) : ∃ H, BUMask Q e o o B H ∧ ¬ CountDvd Q e o p H := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨n,q,j,k,c,b,g,y,u,l,r,two,en,nn,cube,⟨_,aa,ac⟩,bb,jc,kb,gy,uu,ql,nr⟩ := mask
  have hn := rc_succ (count_one w) two
  have hq := count_add w (count_one w) hn en
  have hj := count_mul w hn hn nn
  have hy := whole_mul w (bp_whole_cube w (.inl hq) cube) (.inl (whole_square w hB bb)) kb
  obtain ⟨l',yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
  have hl := whole_square w hy yy
  obtain ⟨r',hr,ql'⟩ := cd_mul w hq hl
  obtain ⟨H,hH,nr'⟩ := cd_mul w hn hr
  refine ⟨H,⟨n,q,j,k,o,b,o,y,y,l',r',two,en,nn,cube,⟨o,am_zero_left,am_zero_left⟩,
    bb,am_zero_right w (cd_axis w hj),kb,(zero y).1,yy,ql',nr'⟩,?_⟩
  have nc := bv_null_mul w hp null (bv_null_mul w hp null null aa) ac
  have uy : BVAt Q e o p u y := ⟨g,an_swap w gy,bv_null_scale w (.inl hj) nc jc⟩
  have ll := bv_mul w hp hy hy uy uy uu yy
  have rr := bv_mul w hp (.inl hq) (.inl hl) (bv_equal w hp am_refl) ll ql ql'
  have eq := bv_mul w hp (.inl hn) (.inl hr) (bv_equal w hp am_refl) rr nr nr'
  intro hit
  have no : BVAt Q e o p H o :=
    ⟨H,(zero H).1,(bcv_null w hp (.inl hH)).mpr (bhc_signed hit)⟩
  exact keep (bp_even_count w hp hh
    ((bcv_null w hp (.inl hh)).mp (bv_blank w (byz_sq_chain w hp eq no))))

/-- Apply the translated-column bound to the original coefficient
    whenever the linear term vanishes at the retained prime. -/
theorem bza_axis (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (keep : ¬ CountDvd Q e o p h)
    (null : BVNull Q e o p A)
    (ab : BUCoeff Q e o A B h p a) (aa : am_mul Q e o a a b)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (six : IntrinsicSum Q v v k) (ku : am_mul Q e o k u l)
    (lp : am_mul Q e o l p m) : Within Q e o b m := by
  obtain ⟨H,mask',keep'⟩ := bza_axis_mask w hp hA hB mask keep null
  have he : Whole Q e o e := .inl (count_one w)
  have ho : Whole Q e o o := .inl (rc_null am_refl)
  obtain ⟨a',ab'⟩ := (bu_reading w ho hB mask').1.1 p hp.1 hp.2.1
  have rows := bza_traces w hp
  obtain ⟨x,left⟩ := rows.1 e o A B he ho hA hB
  obtain ⟨y,right⟩ := rows.1 e o o B he ho ho hB
  have ao : BVAt Q e o p A o :=
    ⟨A,((an_group w).reversible.toProbeSum.zero (ra_origin w) A).1,null⟩
  have xy := rows.2.2 _ _ _ _ _ _ _ _ x y he ho hA hB he ho ho hB
    (bv_equal w hp am_refl) (bv_equal w hp am_refl) ao (bv_equal w hp am_refl) left right
  have ax := bza_trace w hp hA hB (byz_prime w hp hA hB mask keep ab) left
  have ay := bza_trace w hp ho hB (byz_prime w hp ho hB mask' keep' ab') right
  have eq := am_trans ax (am_trans xy (am_rev ay))
  exact byz_square w hp hB mask' keep' ab' (am_move w aa eq eq am_refl) two three six ku lp

#print axioms bza_axis_mask
#print axioms bza_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
