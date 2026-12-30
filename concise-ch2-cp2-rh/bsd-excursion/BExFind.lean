import BExScan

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

/-- The endpoint belongs to the original row, strictly beyond the cut.
    Both the sign and the magnitude of its double total are retained. -/
def BExHit (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (r j c k b : X) : Prop :=
  ∃ i v y u p z, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Smaller Q e o r i ∧
    BOTotal Q e o G i v ∧ am_mul Q e o j v y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o ∧
    rpow_at Q e o y k u ∧ rpow_at Q e o i b p ∧ am_mul Q e o c p z ∧ Smaller Q e o z u

theorem bex_find (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hj : Whole Q e o j) (hc : rc_count Q e o c)
    (hl : rc_count Q e o l) (lk : IntrinsicSum Q l e k) (sum : IntrinsicSum Q l k b)
    (kg : rpow_at Q e o k k g) (gc : am_mul Q e o g c a)
    (hr : rc_count Q e o r) (ar : Within Q e o a r)
    (blank : ∀ i y, rc_count Q e o i → Within Q e o i r → BOTotal Q e o F i y → SameRow Q y o)
    (hn : rc_count Q e o n)
    (total : BOTotal Q e o (BODiv Q e o F) n v) (jv : am_mul Q e o j v x)
    (sq : am_mul Q e o n n s) (large : Smaller Q e o s x) :
    BExHit Q e o F r j c k b := by
  obtain ⟨i,_,t,y,u,p,z,hi,ni,_,_,it,jt,hy,yk,ib,cp,zu⟩ :=
    (bex_limit w data hj hc hl lk sum kg gc hr ar blank hn total jv sq).resolve_right
      (read_no_back w large)
  have ny : ¬ SameRow Q y o := by
    intro yo
    have uo := bmo_mono w hy (rc_null am_refl)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yo⟩ yk (bmo_zero w hl lk)
    exact read_no_back w zu (within_trans w uo
      ⟨z,count_mul w hc (bmo_count w hi ib) cp,((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩)
  have ri := (bds_bound w (.inl hi) hr).resolve_right
    (fun ir => ny ((am_zero w jt).mpr (.inr (blank i t hi ir it))))
  exact ⟨i,t,y,u,p,z,hi,ni,ri,it,jt,hy,ny,yk,ib,cp,zu⟩

theorem bex_restore (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (tail : BRvTail Q e o G r R) (hit : BExHit Q e o R r j c k b) :
    BExHit Q e o G r j c k b := by
  obtain ⟨i,t,y,u,p,z,hi,ni,ri,it,jt,hy,ny,yk,ib,cp,zu⟩ := hit
  obtain ⟨v,iv⟩ := (bo_sum_data w (bo_sum_data w data)).1 i hi ni
  exact ⟨i,v,y,u,p,z,hi,ni,ri,iv,am_move w jt am_refl ((tail i v t hi iv it).2 ri) am_refl,
    hy,ny,yk,ib,cp,zu⟩

#print axioms BExHit
#print axioms bex_find
#print axioms bex_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
