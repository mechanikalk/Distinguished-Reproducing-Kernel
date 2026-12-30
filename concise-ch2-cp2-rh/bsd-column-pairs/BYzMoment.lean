import BYzCost
import BYzMean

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

theorem byz_pairs (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) :
    BYzData Q e o (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) :=
  byz_sums (R':=BYzEqual Q e o A p) w
    (fun _ => byz_equal w hp hA) (fun _ => byz_other w hp hA) hp.1

/-- Count the ordered pairs of hits of the same translated cubic.
    The common part p−1 contributes (p−1)p², the remaining part p
    times the number of equal pairs of cubic readings. -/
theorem byz_raw (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (ht : rc_count Q e o t) (te : IntrinsicSum Q t e p)
    (tp : am_mul Q e o t p i) (ip : am_mul Q e o i p j)
    (coll : BYzSum Q e o p (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) b) (pb : am_mul Q e o p b c)
    (read : BYzSum Q e o p (BYzProd Q e o
      (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c) (fun B c => BYzSum Q e o p (BYzCol Q e o A p B) c)) a) :
    IntrinsicSum Q j c a := by
  have rows := fun B hB => byz_col (B:=B) w hp hA (.inl hB)
  have cols := fun x hx => byz_vary (x:=x) w hp hA hx
  have grid := byz_curve w hp hA
  have data := byz_cross (R':=BYzCol Q e o A p) w hp.1 grid rows cols
  obtain ⟨s,swap⟩ := byz_exist w data hp.1
  have eq := byz_dot (R':=BYzCol Q e o A p) w hp.1 grid rows cols read swap
  apply (ag_rows w am_refl am_refl (am_rev eq)).mp
  exact byz_charge w hp data (byz_pairs w hp hA) (count_mul w ht hp.1 tp)
    (fun _ _ _ _ hx left right => byz_charge_row w hp hA two odd ht te hx left right tp)
    swap coll ip pb

/-- Subtract the p diagonal pairs and center the affine counts at p.
    The sum of squares of the signed readings is now exactly p times
    the off-diagonal count, with the identical linear term A. -/
theorem byz_moment (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (two : IntrinsicSum Q e e u) (odd : ¬ CountDvd Q e o p u)
    (coll : BYzSum Q e o p (fun x s => BYzSum Q e o p (BYzEqual Q e o A p x) s) b) (pd : IntrinsicSum Q p d b) :
    BYzSum Q e o p (BYzTrace Q e o A p) o ∧
      ∃ s, BYzSum Q e o p (BYzProd Q e o (BYzTrace Q e o A p) (BYzTrace Q e o A p)) s ∧ am_mul Q e o p d s := by
  have grp := an_group w
  obtain ⟨t,ht,te⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨i,hi,tp⟩ := cd_mul w ht hp.1
  obtain ⟨j,_,ip⟩ := cd_mul w hi hp.1
  obtain ⟨m,hm,sq⟩ := cd_mul w hp.1 hp.1
  obtain ⟨l,_,cube⟩ := cd_mul w hp.1 hm
  obtain ⟨c,pb,_⟩ := am_total w (cd_axis w hp.1) b
  have grid := byz_curve w hp hA
  obtain ⟨a,read⟩ := byz_exist w (byz_product w grid grid) hp.1
  have raw := byz_raw w hp hA two odd ht te tp ip coll pb read
  obtain ⟨mean,s,energy,sl⟩ := byz_center w hp hA sq cube (byz_mass w hp hA sq) read
  have im := ad_right w grp te tp am_one_left sq
  have jl := ad_right w grp im ip sq (aq_comm w cube (cd_axis w hm))
  obtain ⟨v,pv,_⟩ := am_total w (cd_axis w hp.1) d
  have mc := ag_distrib w pd sq pv pb
  have vs := grp.cancel (defect_assoc w jl mc raw) (an_swap w sl) am_refl
  exact ⟨mean,s,energy,am_move w pv am_refl am_refl vs⟩

#print axioms byz_pairs
#print axioms byz_raw
#print axioms byz_moment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
