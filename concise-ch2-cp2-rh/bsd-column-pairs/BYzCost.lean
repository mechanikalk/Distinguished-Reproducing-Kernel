import BYzCharge
import BYzMix
import BYzEqualBase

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

/-- A pair of abscissas costs p−1 hits across the constant terms,
    plus an extra p exactly when their cubic readings coincide. -/
theorem byz_cost (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (ht : IntrinsicSum Q t e p) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (prod : BYzSum Q e o p
      (BYzProd Q e o (fun B a => BYzCol Q e o A p B x a) (fun B a => BYzCol Q e o A p B y a)) s)
    (hit : BYzEqual Q e o A p x y d) (pd : am_mul Q e o p d l) :
    IntrinsicSum Q t l s := by
  obtain ⟨a,b,xa,yb,dec⟩ := hit
  have ha := byz_whole w hA hx xa
  have hb := byz_whole w hA hy yb
  obtain ⟨n,mix,same,diff⟩ := byz_mix w hp two odd ha hb
  have sn : SameRow Q s n := by
    refine byz_match w (byz_product w (byz_root w hp ha) (byz_root w hp hb)) ?_ prod mix
    rintro B v z hB ⟨i,j,⟨a',xa',left⟩,⟨b',yb',right⟩,ij⟩ ⟨r,q,fr,gr,rq⟩
    exact am_congr w ij rq
      (byz_root_same w hp (byz_cubic_same w am_refl xa' xa) am_refl left fr)
      (byz_root_same w hp (byz_cubic_same w am_refl yb' yb) am_refl right gr)
  have grp := an_group w
  rcases dec with ⟨ab,de⟩|⟨miss,do'⟩
  · obtain ⟨z,nz,pz⟩ := same ab
    have lp := am_congr w pd (am_one_right w (cd_axis w hp.1)) am_refl de
    obtain ⟨r,tr⟩ := grp.reversible.toProbeSum.total t p
    have rn := grp.cancel (an_swap w (bp_swap w ht pz tr)) (an_swap w nz) am_refl
    exact (ag_rows w am_refl (am_rev lp) (am_trans rn (am_rev sn))).mp tr
  have lo := (am_zero w pd).mpr (.inr do')
  have tn := grp.cancel (an_swap w ht) (an_swap w (diff miss)) am_refl
  exact (rc_add_zero w lo).mpr (am_trans tn (am_rev sn))

theorem byz_charge_row (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (ht : rc_count Q e o t) (te : IntrinsicSum Q t e p) (hx : rc_count Q e o x)
    (left : BYzSum Q e o p (BYzProd Q e o
      (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c) (fun B a => BYzCol Q e o A p B x a)) a)
    (right : BYzSum Q e o p (BYzEqual Q e o A p x) b)
    (tp : am_mul Q e o t p i) (pb : am_mul Q e o p b c) :
    IntrinsicSum Q i c a := by
  have rows := fun B hB => byz_col (B:=B) w hp hA (.inl hB)
  have cols := fun y hy => byz_vary (x:=y) w hp hA hy
  have data := byz_cross (R':=BYzCol Q e o A p) w hp.1 (cols x hx) rows cols
  obtain ⟨s,swap⟩ := byz_exist w data hp.1
  obtain ⟨r,rev⟩ := byz_exist w (byz_product w (cols x hx) (byz_curve w hp hA)) hp.1
  have ar := byz_reverse w (byz_curve w hp hA) (cols x hx) left rev
  have rs := byz_dot (R':=BYzCol Q e o A p) w hp.1 (cols x hx) rows cols rev swap
  apply (ag_rows w am_refl am_refl (am_rev (am_trans ar rs))).mp
  exact byz_charge w hp data (byz_equal w hp hA hx) ht
    (fun _ _ _ _ hy => byz_cost w hp hA two odd te hx hy) swap right tp pb

#print axioms byz_cost
#print axioms byz_charge_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
