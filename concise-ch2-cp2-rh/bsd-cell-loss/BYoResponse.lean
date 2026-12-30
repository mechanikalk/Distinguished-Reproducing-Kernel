import BYoScan
import BSlStride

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

/-- Retain the exact endpoint N = d n + (d − 1) in the stride proof. -/
theorem byo_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (dd : IntrinsicSum Q d d c) (cn : am_mul Q e o c n l)
    (orig : BOTotal Q e o F n u) :
    ∃ N v, rc_count Q e o N ∧ ¬ SameRow Q N o ∧ Within Q e o n N ∧
      Within Q e o N l ∧ (∃ r a, rc_count Q e o r ∧ IntrinsicSum Q r e d ∧
        am_mul Q e o d n a ∧ IntrinsicSum Q a r N) ∧
      BKAt Q e o F N d v ∧ am_mul Q e o d u v := by
  obtain ⟨r,hr,re⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨a,ha,dn⟩ := cd_mul w hd hn
  obtain ⟨N,ar⟩ := (an_group w).reversible.toProbeSum.total a r
  have hN := count_add w ha hr ar
  have nN : ¬ SameRow Q N o := fun no => aq_live w dn nd nn
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl no).mp ar)).1
  have na := be_mono w hn (be_pos w hd nd) (am_one_right w (cd_axis w hn))
    (aq_comm w dn (cd_axis w hn))
  have da := be_mono w hd (be_pos w hn nn) (am_one_right w (cd_axis w hd)) dn
  have ra := within_trans w ⟨e,count_one w,re⟩ da
  have Nl := bds_harmonic_add w (bo_inside w) ra ar (ad_right w (an_group w) dd dn dn cn)
  obtain ⟨v,hit⟩ := (bk_at_data w data hN).1 d hd nd
  exact ⟨N,v,hN,nN,within_trans w na ⟨r,hr,ar⟩,Nl,⟨r,a,hr,re,dn,ar⟩,hit,
    bsl_endpoint w data hd nd hn hr re dn ar orig hit⟩

/-- A single endpoint and a single stride value work for all insertions.
    In particular, the two signs of the reading cannot be selected separately. -/
theorem byo_response (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pc : IntrinsicSum Q p p q) (qb : am_mul Q e o q n b) (orig : BOTotal Q e o G n u) :
    ∃ N δ, rc_count Q e o N ∧ ¬ SameRow Q N o ∧ Within Q e o n N ∧ Within Q e o N b ∧
      (∃ r a, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ am_mul Q e o p n a ∧ IntrinsicSum Q a r N) ∧
      BKAt Q e o G N p δ ∧ am_mul Q e o p u δ ∧
      ∀ F x y t d, BYoScan Q e o A B p F x y t d →
        ∃ v z, BMvRead Q e o A B p i F G N v ∧
          BMvRead Q e o A B p i (BVInsert Q F x y) G N z ∧ IntrinsicSum Q z δ v := by
  obtain ⟨N,δ,hN,nN,low,high,whereN,atp,pu⟩ :=
    byo_at w data hp.1 hp.2.1 hn nn pc qb orig
  refine ⟨N,δ,hN,nN,low,high,whereN,atp,pu,?_⟩
  rintro F x y t d ⟨m,_,a,s,c,r,_,_,pp,_,first,last,_,ca,_⟩
  have before : BARead Q e o A B p F a s := ⟨m,pp,first⟩
  have after : BARead Q e o A B p (BVInsert Q F x y) c r := ⟨m,pp,last⟩
  obtain ⟨v,left⟩ := (byd_supply w data hp hi before hN nN).1
  obtain ⟨z,right⟩ := (byd_supply w data hp hi after hN nN).1
  exact ⟨v,z,left,right,byd_loss w data hp hN nN before after ca atp left right⟩

#print axioms byo_at
#print axioms byo_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
