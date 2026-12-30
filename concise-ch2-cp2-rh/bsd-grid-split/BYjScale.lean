import BYjSum
import BYjSparse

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

/-- The price per possible prime is K n³. Pay the precision and K
    before taking the cutoff in the prime count, then cancel n³. -/
theorem byj_scale (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (hm : rc_count Q e o m) (mk : am_mul Q e o m k j)
    (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s u) (ss : am_mul Q e o s s t)
    (ku : am_mul Q e o k u b) (ba : am_mul Q e o b a c)
    (ja : am_mul Q e o j a d) (dn : Within Q e o d n)
    (box : Box Q e o v c) (mv : am_mul Q e o m v x) : Box Q e o x t := by
  have hu := count_mul w hn (count_mul w hn hn nn) ns
  obtain ⟨l,mb,_⟩ := am_total w (cd_axis w hm) b
  obtain ⟨r,mc,_⟩ := am_total w (cd_axis w hm) c
  obtain ⟨y,ud,_⟩ := am_total w (cd_axis w hu) d
  obtain ⟨z,nu,_⟩ := am_total w (cd_axis w hn) u
  have zt := am_congr w (am_compose w nn ns nu) ss am_refl am_refl
  have uj := aq_comm w (am_compose w mk ku mb) (cd_axis w hu)
  have ry := am_congr w (am_compose w mb ba mc) (am_compose w uj ja ud) am_refl am_refl
  have un := am_move w (aq_comm w nu (cd_axis w hu)) am_refl am_refl zt
  exact be_extent w (be_mono w hu dn (am_move w ud am_refl am_refl (am_rev ry)) un)
    (bq_box_mul w (be_self w hm) box mv mc)

/-- Bound either the signed sum or the sum of its termwise magnitudes.
    The same cutoff works for all assignments to all prime grids. -/
theorem byj_scale_all (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (hm : rc_count Q e o m) :
    ∃ l, rc_count Q e o l ∧ ∀ n s t v x, rc_count Q e o n → Within Q e o l n →
      am_mul Q e o n n s → am_mul Q e o s s t →
      ∀ F, BYjWeight Q e o F →
      (BOScan Q e o (BLAt Q e o G F n) o n v ∨
       BOScan Q e o (BSmSize Q e o (BLAt Q e o G F n)) o n v) →
      am_mul Q e o m v x → Box Q e o x t := by
  obtain ⟨j,hj,mk⟩ := cd_mul w hm hk
  obtain ⟨l,hl,save⟩ := byj_sparse w hj
  refine ⟨l,hl,?_⟩
  intro n s t v x hn ln nn ss F weight scan mv
  obtain ⟨u,hu,ns⟩ := cd_mul w hn (count_mul w hn hn nn)
  obtain ⟨b,hb,ku⟩ := cd_mul w hk hu
  obtain ⟨a,tally⟩ := bo_exists w (bfs_keep w (ba_ones w) (bpg_prime w)) (rc_null am_refl) hn
  obtain ⟨c,ba,_⟩ := am_total w (cd_axis w hb) a
  obtain ⟨d,ja,_⟩ := am_total w (cd_axis w hj) a
  refine byj_scale w hn hm mk nn ns ss ku ba ja (save n a d hn ln tally ja) ?_ mv
  have each := fun p y hp np py =>
    byj_charge w data hk linear weight hn nn ns ku (p:=p) (x:=y) hp np py
  rcases scan with raw|abs
  · exact byj_sum w hb each raw tally ba
  refine byj_sum w hb ?_ abs tally ba
  rintro p y hp np ⟨_,z,pz,zy|yz⟩
  · obtain ⟨ok,zero⟩ := each p z hp np pz
    exact ⟨bo_box w zy ok,fun no => am_trans (am_rev zy) (zero no)⟩
  obtain ⟨ok,zero⟩ := each p z hp np pz
  exact ⟨be_neg w (an_swap w yz) ok,fun no => (rc_add_zero w (zero no)).mp yz⟩

#print axioms byj_scale
#print axioms byj_scale_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
