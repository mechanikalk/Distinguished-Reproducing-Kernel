import BJtShift
import BJtUnit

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

/-- When the original trace is a signed unit, use the next
    multiple of the same prime. The new multiplier has magnitude
    p-1. The sign prefactor is the original trace itself. -/
theorem bjt_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p)
    (fresh : ¬ CountDvd Q e o p u) (keep : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (pp : am_mul Q e o p p d) (du : am_mul Q e o d u v)
    (na : ¬ SameRow Q a o) (box : Box Q e o a e) (odd : ¬ IntrinsicSum Q e e p) :
    ∃ b, Whole Q e o b ∧ ¬ Box Q e o b e ∧
      (∃ r, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ Box Q e o b r) ∧
      ∀ G, BJtLaw Q e o p b (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) G →
        ∀ m x y, rc_count Q e o m → ¬ SameRow Q m o → BKStride Q e o G d m x →
          BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h) m y → am_mul Q e o a x y := by
  have src := bu_data w (bu_law w hA hB hh)
  have ha := src.2.1 p a hp.1 hp.2.1 pa
  have data := bfs_keep w src (bic_test w hu)
  obtain ⟨b,hb,big,cost,identity⟩ := bjt_unit w ha na box hp odd
  refine ⟨b,hb,big,cost,?_⟩
  intro G law
  refine bjt_shift w hu (count_mul w hp.1 hp.1 pp) ha du (bjt_stable w hu hp fresh pp) ?_
  intro n m x y hn nn dn nx my
  obtain ⟨i,hi,pn⟩ := cd_mul w hp.1 hn
  have ni := aq_live w pn hp.2.1 nn
  obtain ⟨r,nr⟩ := data.1 n hn nn
  obtain ⟨s,ns⟩ := (bk_stride w data hp.1 hp.2.1).1 n hn nn
  obtain ⟨z,iz⟩ := data.1 i hi ni
  obtain ⟨U,V,ar,ps,zv⟩ := bjt_column w hA hB hh hu hp fresh keep pa hn nn pn nr ns iz
  obtain ⟨t,k,az,pr,yk⟩ := bjt_column w hA hB hh hu hp fresh keep pa hi ni
    (bhc_assoc w pp pn dn) iz (.inl ⟨n,hn,pn,nr⟩) my
  obtain ⟨l,ay,_⟩ := am_total w (am_star_axis w (whole_real w ha)) y
  obtain ⟨_,br,lv⟩ := identity r V z U t k y l ar zv az pr yk ay
  obtain ⟨_,_,br',ps',xv⟩ := law n r s x hn nn nr ns nx
  have lx := (an_group w).cancel (an_swap w ((ag_rows w am_refl
    (am_congr w ps ps' am_refl am_refl) am_refl).mp lv)) (an_swap w xv)
    (am_congr w br br' am_refl am_refl)
  exact bjt_twice w ha na box (am_move w ay am_refl am_refl lx)

#print axioms bjt_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
