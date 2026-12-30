import BHsPay
import BHsLower
import BHsDivide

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

variable {F₁ X₁ : X}

/-- The same bracket controls the harmonic upper bound and the absolute lower bound. -/
theorem bhs_compare (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (scale : BMagCover Q e o s (BSmSize Q e o G))
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (hk : rc_count Q e o k) (hF : rc_count Q e o F₁)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d p) (eight : am_mul Q e o d p q)
    (ss : IntrinsicSum Q s s t) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (tt : am_mul Q e o t t d₁) (dd : IntrinsicSum Q d₁ d₁ a) (aa : IntrinsicSum Q a a b)
    (hb : rc_count Q e o b) (hg : rc_count Q e o g)
    (bg : am_mul Q e o b s g) (qg : am_mul Q e o q g c) (nc : ¬ SameRow Q c o)
    (ck : am_mul Q e o c k F₁)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x i) (ii : am_mul Q e o i i m)
    (mz : IntrinsicSum Q m m z) (zn : Within Q e o z n)
    (tx : am_mul Q e o t x j) (jj : am_mul Q e o j j u)
    (uN : IntrinsicSum Q u u N) (nN : Within Q e o n N)
    (avg : ∀ L H U V k, BIvHarmonic Q e o N L H →
      rpow_at Q e o L e U → rpow_at Q e o H e V → am_mul Q e o U F₁ k →
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n N →
        BHsAverage Q e o G k V n)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (cover : BACovers Q e o N l)
    (sl : am_mul Q e o s l r)
    (hw : Whole Q e o X₁) (mean : BOTotal Q e o (BSpSlice Q e o G r) n X₁)
    (absMean : BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) r) n A)
    (kx : am_mul Q e o k X₁ x₁) : Box Q e o x₁ A := by
  have hj := count_mul w ht hx tx
  have hu := count_mul w hj hj jj
  have hN := count_add w hu hu uN
  have hr := count_mul w hs hl sl
  obtain ⟨hm,_,_⟩ := bmag_bounds w hs ns hx nx sx ii
  have mn := within_trans w (show Within Q e o m z from ⟨m,hm,mz⟩) zn
  have mc : BACovers Q e o m l :=
    fun _ hd nd dm => cover _ hd nd (within_trans w dm (within_trans w mn nN))
  obtain ⟨U,left⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hx
  obtain ⟨V,right⟩ := bo_exists w (bnp_part w (ba_ones w) hl) (rc_null am_refl) hN
  have hU := (bws_live w hx nx hl nl left).1
  have hV := (biv_seen w right (fun _ _ _ _ _ => bnp_count w)).1
  have full : BIvHarmonic Q e o N l V :=
    ⟨hl,nl,hV,_,bnp_part w (ba_ones w) hl,bmag_ones w hl cover,right⟩
  obtain ⟨W,size⟩ := bo_exists w (bnp_part w (bmag_size_data w data) hr) (rc_null am_refl) hm
  have UW := scale x i m l r U W hx nx sx ii hl mc sl left size
  obtain ⟨R,_,mU⟩ := cd_mul w hm hU
  obtain ⟨hA,RA⟩ := bhs_lower w data hm mz zn hr size hU UW absMean mU
  obtain ⟨T,_,bU⟩ := cd_mul w hb hU
  have VT := bws_harmonic w ht nt hx nx tx jj uN hl cover left right tt dd aa bU
  have qM := bhs_eight w two four eight sx ii ss tx jj uN
  obtain ⟨I,hI,Vs⟩ := cd_mul w hV hs
  obtain ⟨J,_,In⟩ := cd_mul w hI hn
  obtain ⟨y,fx,_⟩ := am_total w (cd_axis w hF) X₁
  have box := bhs_divide w hn nz nN full hs ns sl hF hw mean Vs In fx avg
  exact bhs_pay w hs hb hg hm hU hA hk hw two four eight bg qg nc ck
    mU RA bU VT hV qM nN Vs In kx fx box

#print axioms bhs_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
