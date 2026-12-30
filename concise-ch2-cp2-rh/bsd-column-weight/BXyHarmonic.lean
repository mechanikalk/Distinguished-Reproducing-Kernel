import BWsHit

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

/-- Use one as the dilation in both applications. The cost is
    independent of the length of the period. -/
theorem bxy_twice (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x m) (mn : IntrinsicSum Q m m n)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (left : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n v)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (qu : am_mul Q e o q u y) : Within Q e o v y :=
  bws_harmonic w (count_one w) (am_one_live w) hx nx am_one_left xx mn hl
    cover left right am_one_left two four qu

/-- For n = 2s⁴ and r = t l, the harmonic scan at n cleared by r
    costs at most 16t times the scan at s cleared by l. -/
theorem bxy_harmonic (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (ss : am_mul Q e o s s i) (ii : am_mul Q e o i i m) (mn : IntrinsicSum Q m m n)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (tl : am_mul Q e o t l r)
    (small : BACovers Q e o s l) (all : BACovers Q e o n r)
    (left : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o s u)
    (right : BOScan Q e o (BNpPart Q e o (BAOnes Q e) r) o n v)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (qt : am_mul Q e o q t b) (qb : am_mul Q e o q b z)
    (zu : am_mul Q e o z u y) : Within Q e o v y := by
  have hr := count_mul w ht hl tl
  have src := bnp_part w (ba_ones w) hr
  have hi := count_mul w hs hs ss
  have ni := aq_live w ss ns ns
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i i
  have hj := count_add w hi hi ij
  have im := count_square_bound w hi ii
  have jn := bds_harmonic_add w im im ij mn
  obtain ⟨a,one⟩ := bo_exists w src (rc_null am_refl) hs
  obtain ⟨c,mid⟩ := bo_exists w src (rc_null am_refl) hi
  obtain ⟨d,big⟩ := bo_exists w src (rc_null am_refl) hj
  have tu := bws_scale w hs ht nt hl nl small tl left one
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  obtain ⟨g,qa,_⟩ := am_total w (cd_axis w hq) a
  have bu := am_compose w qt tu qa
  have dg := bxy_twice w hs ns ss ij hr (fun _ hf nf fj =>
    all _ hf nf (within_trans w fj jn)) one big two four qa
  have cg := within_trans w (bsz_flat_mono w src (fun _ _ _ _ => bnp_count w)
    hi hj ⟨i,hi,ij⟩ mid big).2 dg
  obtain ⟨x,qc,_⟩ := am_total w (cd_axis w hq) c
  obtain ⟨y',qg,_⟩ := am_total w (cd_axis w hq) g
  have qy := am_move w qg am_refl am_refl (am_congr w (am_compose w qb bu qg) zu am_refl am_refl)
  exact within_trans w (bxy_twice w hi ni ii mn hr all mid right two four qc)
    (be_mono w hq cg qc qy)

#print axioms bxy_twice
#print axioms bxy_harmonic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
