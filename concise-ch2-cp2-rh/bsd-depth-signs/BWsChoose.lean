import BMdReturn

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

/-- Choose x before either clearing. Every harmonic reading through x
    then pays for the given finite allowance. -/
theorem bws_choose (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (hc : rc_count Q e o c) :
    ∃ x, rc_count Q e o x ∧ ¬ SameRow Q x o ∧ Within Q e o b x ∧
      ∀ l u y, rc_count Q e o l → BACovers Q e o x l →
        BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u →
        am_mul Q e o c l y → Within Q e o y u := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,cc⟩ := plus c c
  obtain ⟨d,hd,nd,large⟩ := bds_harmonic w (count_add w hc hc cc)
  obtain ⟨x,db⟩ := plus d b
  have hx := count_add w hd hb db
  have nx : ¬ SameRow Q x o := fun xo => nd
    (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hb)
      ((ag_rows w am_refl am_refl xo).mp db)).1
  refine ⟨x,hx,nx,⟨d,hd,an_swap w db⟩,?_⟩
  intro l u y hl cover scan cl
  have src := bnp_part w (ba_ones w) hl
  have dx : Within Q e o d x := ⟨b,hb,db⟩
  have all : BACovers Q e o d l := fun _ hi ni lim => cover _ hi ni (within_trans w lim dx)
  obtain ⟨v,early⟩ := bo_exists w src (rc_null am_refl) hd
  obtain ⟨hv,vu⟩ := bsz_flat_mono w src (fun _ _ _ _ => bnp_count w) hd hx dx early scan
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,yy⟩ := plus y y
  obtain ⟨r,vv⟩ := plus v v
  have kl := am_compose w ((ri_double w two).mpr cc) cl ((ri_double w two).mpr yy)
  have qr := large _ l v q src hl (bmag_ones w hl all) early kl r vv
  exact within_trans w (be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    (count_mul w hc hl cl) hv ((ri_double w two).mpr yy) ((ri_double w two).mpr vv) qr) vu

theorem bws_live (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (hl : rc_count Q e o l)
    (nl : ¬ SameRow Q l o) (scan : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u) :
    rc_count Q e o u ∧ ¬ SameRow Q u o := by
  have first : BNpPart Q e o (BAOnes Q e) l e l :=
    .inr ⟨l,e,hl,am_one_left,am_refl,.inl ⟨count_one w,am_one_right w (cd_axis w hl)⟩⟩
  obtain ⟨a,ha,la⟩ := bnp_sum_hit w (bnp_part w (ba_ones w) hl)
    (fun _ _ _ _ => bnp_count w) hx scan (count_one w) (am_one_live w) (be_pos w hx nx) first
  exact ⟨count_add w hl ha la,fun uo => nl (ro_proper w (roc_nonnegative w hl)
    (roc_nonnegative w ha) ((ag_rows w am_refl am_refl uo).mp la)).1⟩

#print axioms bws_choose
#print axioms bws_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
