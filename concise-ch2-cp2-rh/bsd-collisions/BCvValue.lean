import BCvNull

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

/-- The ordinate gives the other reading of the same residue. -/
def BCvRoot (Q : X → X → Prop) (e o p y t : X) : Prop :=
  ∃ v, am_mul Q e o y y v ∧ BVAt Q e o p v t

theorem bcv_at_move (w : rw_marked Q e o f M D P) (hit : BVAt Q e o p x a)
    (xy : SameRow Q x y) (ab : SameRow Q a b) : BVAt Q e o p y b := by
  obtain ⟨z,az,nz⟩ := hit
  exact ⟨z,(ag_rows w ab am_refl xy).mp az,nz⟩

theorem bcv_value_move (w : rw_marked Q e o f M D P)
    (hit : BCvValue Q e o A B p x t) (xy : SameRow Q x y) (tu : SameRow Q t u) :
    BCvValue Q e o A B p y u := by
  obtain ⟨r,s,l,v,⟨a,xx,xa⟩,Ax,rs,lB,vt⟩ := hit
  exact ⟨r,s,l,v,⟨a,am_move w xx xy xy am_refl,am_move w xa xy am_refl am_refl⟩,
    am_move w Ax am_refl xy am_refl,rs,lB,bcv_at_move w vt am_refl tu⟩

/-- The label is available on every abscissa and independent of
    its name, with exactly one representative below the prime. -/
def BCvRange (Q : X → X → Prop) (e o p : X) (R : X → X → Prop) : Prop :=
  (∀ x, rc_count Q e o x → ∃ t, rc_count Q e o t ∧ Smaller Q e o t p ∧ R x t) ∧
  (∀ x t u, rc_count Q e o t → rc_count Q e o u → Smaller Q e o t p → Smaller Q e o u p →
    R x t → R x u → SameRow Q t u) ∧
  ∀ x y t u, R x t → SameRow Q x y → SameRow Q t u → R y u

theorem bcv_value (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) :
    BCvRange Q e o p (BCvValue Q e o A B p) := by
  have grp := an_group w
  refine ⟨?_,?_,fun _ _ _ _ => bcv_value_move w⟩
  · intro x hx
    obtain ⟨_,_,r,s,l,v,_,rx,Ax,rs,lB,_,_⟩ := bu_error w hA hB (.inl hx) (.inl hx)
    have hv := whole_add w (whole_add w (bp_whole_cube w (.inl hx) rx)
      (whole_mul w hA (.inl hx) Ax) rs) hB lB
    obtain ⟨t,ht,tp,vt⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) hv am_one_left
    exact ⟨t,ht,tp,r,s,l,v,rx,Ax,rs,lB,vt⟩
  rintro x t u ht hu tp up ⟨r,s,l,v,⟨a,xx,xa⟩,Ax,rs,lB,vt⟩
    ⟨r',s',l',v',⟨b,xx',xb⟩,Ax',rs',lB',vu⟩
  have rr := am_congr w xa xb am_refl (am_congr w xx xx' am_refl am_refl)
  have ll := grp.single ((ag_rows w rr (am_congr w Ax Ax' am_refl am_refl) am_refl).mp rs) rs'
  have vv := grp.single ((ag_rows w ll am_refl am_refl).mp lB) lB'
  exact bv_unique w hp ht hu tp up (bcv_at_move w vt vv am_refl) vu

theorem bcv_root (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    BCvRange Q e o p (BCvRoot Q e o p) := by
  constructor
  · intro y hy
    obtain ⟨v,hv,yy⟩ := cd_mul w hy hy
    obtain ⟨t,ht,tp,vt⟩ := bv_reduce w hp (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) (.inl hv) am_one_left
    exact ⟨t,ht,tp,v,yy,vt⟩
  constructor
  · rintro y t u ht hu tp up ⟨_,yy,vt⟩ ⟨_,yy',vu⟩
    exact bv_unique w hp ht hu tp up
      (bcv_at_move w vt (am_congr w yy yy' am_refl am_refl) am_refl) vu
  rintro _ _ _ _ ⟨v,yy,vt⟩ yz tu
  exact ⟨v,am_move w yy yz yz am_refl,bcv_at_move w vt am_refl tu⟩

/-- The original error vanishes precisely when the two readings agree. -/
theorem bcv_probe (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hit : BCvValue Q e o A B p x t) :
    BUProbe Q e o A B p x y ↔ BCvRoot Q e o p y t := by
  obtain ⟨r,s,l,v,rx,Ax,rs,lB,vt⟩ := hit
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,ha,yy⟩ := cd_mul w hy hy
  obtain ⟨z,az⟩ := grp.reversible.onto a v
  have err : BUError Q e o A B x y z := ⟨r,s,l,v,a,rx,Ax,rs,lB,yy,az⟩
  have hv := whole_add w (whole_add w (bp_whole_cube w (.inl hx) rx)
    (whole_mul w hA (.inl hx) Ax) rs) hB lB
  have hz := bpo_diff w hv (.inl ha) (an_swap w az)
  constructor
  · intro probe
    obtain ⟨b,zz,_⟩ := am_total w (am_star_axis w (whole_real w hz)) z
    have pb := probe z e z b err (count_one w)
      (fun hit => bsp_avoid_unit w e p hp hit hit) hz am_one_left zz
    have nz := (bcv_null w hp hz).mpr
      ((bp_even_product w hp hz hz zz (bhc_signed pb)).elim (fun h => h) (fun h => h))
    exact ⟨a,yy,bv_diff w hp (show BVAt Q e o p z o from ⟨z,(zero z).1,nz⟩)
      vt (an_swap w az) (zero t).1⟩
  rintro ⟨a',yy',at'⟩ z' d u b alt hd _ hu dz uu
  have at₁ := bcv_at_move w at' (am_congr w yy' yy am_refl am_refl) am_refl
  have nz := bv_blank w (bv_diff w hp at₁ vt az (zero t).2)
  exact bv_square w hp nz hu (am_move w dz am_refl (bu_error_unique w alt err am_refl am_refl)
    am_refl) hd uu

#print axioms BCvRoot
#print axioms bcv_at_move
#print axioms bcv_value_move
#print axioms BCvRange
#print axioms bcv_value
#print axioms bcv_root
#print axioms bcv_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
