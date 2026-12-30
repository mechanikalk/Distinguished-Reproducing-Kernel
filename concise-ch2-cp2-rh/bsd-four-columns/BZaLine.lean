import BZaValue
import BZaVia
import BZaPerm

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

variable {C' D' : X}

/-- Evaluation commutes with the common displacement. Any label
    seen on the shifted entry agrees with the displaced value. -/
theorem bza_line_at (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (hi : rc_count Q e o i) (ht : rc_count Q e o t)
    (base : BZaEval Q e o a b c d i z) (step : BZaEval Q e o A B C' D' i k)
    (rise : BZaRise Q e o t z k v)
    (along : BZaVia Q e o A B C' D' (fun a b c d => BZaCell Q e o p a b c d i) a b c d t u) :
    ∃ x, Whole Q e o x ∧ BVAt Q e o p x v ∧ BZaSign Q e o p x u := by
  obtain ⟨_,_,_,_,aa,bb,cc,dd,x,eval,sign⟩ := along
  have atV := bza_rise_eval w ht aa bb cc dd base step rise
  have ha' := bza_rise_whole w ht ha hA aa
  have hb' := bza_rise_whole w ht hb hB bb
  have hc' := bza_rise_whole w ht hc hC cc
  have hd' := bza_rise_whole w ht hd hD dd
  exact ⟨x,bza_eval_whole w ha' hb' hc' hd' hi eval,
    bza_eval_at w hp ha' hb' hc' hi (bv_equal w hp am_refl) (bv_equal w hp am_refl)
      (bv_equal w hp am_refl) (bv_equal w hp am_refl) (bv_equal w hp am_refl) eval atV,sign⟩

/-- At a nonzero displacement the labels run through the complete
    prime scan, whose signed total is zero. -/
theorem bza_line (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (hi : rc_count Q e o i) (at_i : BZaEval Q e o A B C' D' i k)
    (non : ¬ BVNull Q e o p k)
    (read : BYzSum Q e o p
      (BZaVia Q e o A B C' D' (fun a b c d => BZaCell Q e o p a b c d i) a b c d) s) :
    SameRow Q s o := by
  obtain ⟨z,base⟩ := bza_eval w ha hb hc hd hi
  have hz := bza_eval_whole w ha hb hc hd hi base
  have hk := bza_eval_whole w hA hB hC hD hi at_i
  have data := (bza_via w hp hA hB hC hD (bza_value w hp hi)).2 a b c d ha hb hc hd
  refine bza_perm w hp hz hk non data (bza_sign_data w hp) ?_ read (bza_zero w hp)
  intro t y u l r v ht _ hy _ kt zr vy along sign
  obtain ⟨x,hx,xv,atX⟩ := bza_line_at w hp ha hb hc hd hA hB hC hD hi ht base at_i
    ⟨r,aq_comm w kt (cd_axis w ht),zr⟩ along
  exact bza_sign_eq w hp hx (.inl hy) (byz_sq_chain w hp xv vy) atX sign

/-- At a zero displacement the same abscissa keeps its signed
    reading for every value of the common multiplier. -/
theorem bza_fixed (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b) (hc : Whole Q e o c) (hd : Whole Q e o d)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hC : Whole Q e o C') (hD : Whole Q e o D')
    (hi : rc_count Q e o i) (ht : rc_count Q e o t)
    (zero : ∀ v, BZaEval Q e o A B C' D' i v → SameRow Q v o)
    (at_i : BZaCell Q e o p a b c d i s)
    (along : BZaVia Q e o A B C' D' (fun a b c d => BZaCell Q e o p a b c d i) a b c d t u) :
    SameRow Q s u := by
  obtain ⟨z,base,sign⟩ := at_i
  obtain ⟨k,step⟩ := bza_eval w hA hB hC hD hi
  have tk := am_move w (am_zero_right w (cd_axis w ht)) am_refl (am_rev (zero k step)) am_refl
  have rise : BZaRise Q e o t z k z :=
    ⟨o,tk,((an_group w).reversible.toProbeSum.zero (ra_origin w) z).2⟩
  obtain ⟨x,hx,xz,atX⟩ := bza_line_at w hp ha hb hc hd hA hB hC hD hi ht base step rise along
  exact bza_sign_eq w hp (bza_eval_whole w ha hb hc hd hi base) hx
    (byz_sq_rev w hp xz) sign atX

#print axioms bza_line_at
#print axioms bza_line
#print axioms bza_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
