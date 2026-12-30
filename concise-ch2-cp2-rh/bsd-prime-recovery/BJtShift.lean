import BJtColumn
import BJtLaw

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

/-- Restrict at the original indices. On the d-multiples the old
    restriction and the new one agree, even beyond the first power. -/
theorem bjt_shift (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hd : rc_count Q e o d) (hc : Whole Q e o c)
    (du : am_mul Q e o d u v) (stable : BFsStable Q e o d (CountDvd Q e o u))
    (eq : ∀ n m x y, rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o d n m →
      G n x → BFsKeep Q o (CountDvd Q e o u) F m y → am_mul Q e o c x y) :
    ∀ m x y, rc_count Q e o m → ¬ SameRow Q m o → BKStride Q e o G d m x →
      BFsKeep Q o (CountDvd Q e o v) F m y → am_mul Q e o c x y := by
  intro m x y _ nm col read
  rcases col with ⟨n,hn,dn,nx⟩|⟨miss,xo⟩
  · have nn := fun no => nm ((am_zero w dn).mpr (.inr no))
    apply eq n m x y hn nn dn nx
    rcases read with ⟨vm,fy⟩|⟨no,yo⟩
    · exact .inl ⟨cd_trans w ⟨d,hd,aq_comm w du (cd_axis w hu)⟩ vm,fy⟩
    refine .inr ⟨?_,yo⟩
    intro um
    obtain ⟨k,hk,uk⟩ := (stable n m hn nn dn).mpr um
    exact no ⟨k,hk,am_compose w du uk dn⟩
  have yo := (read.resolve_left (fun hit => miss (cd_trans w ⟨u,hu,du⟩ hit.1))).2
  exact am_move w (am_zero_right w (am_star_axis w (whole_real w hc))) am_refl (am_rev xo) (am_rev yo)

theorem bjt_stable (w : rw_marked Q e o f M D P) (hu : rc_count Q e o u)
    (hp : CountPrime Q e o p) (fresh : ¬ CountDvd Q e o p u) (pp : am_mul Q e o p p d) :
    BFsStable Q e o d (CountDvd Q e o u) := by
  intro n m hn nn dn
  have stable := bic_stable w hu hp fresh
  obtain ⟨l,hl,pn⟩ := cd_mul w hp.1 hn
  exact (stable n l hn nn pn).trans
    (stable l m hl (aq_live w pn hp.2.1 nn) (bhc_assoc w pp pn dn))

theorem bjt_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p)
    (fresh : ¬ CountDvd Q e o p u) (keep : ¬ CountDvd Q e o p h)
    (pa : BUCoeff Q e o A B h p a) (pu : am_mul Q e o p u v)
    (law : BJtLaw Q e o p a (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) G) :
    ∀ m x y, rc_count Q e o m → ¬ SameRow Q m o → BKStride Q e o G p m x →
      BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h) m y → am_mul Q e o e x y := by
  refine bjt_shift w hu hp.1 (.inl (count_one w)) pu (bic_stable w hu hp fresh) ?_
  intro n m x y hn nn pn nx my
  have data := bfs_keep w (bu_data w (bu_law w hA hB hh)) (bic_test w hu)
  obtain ⟨r,nr⟩ := data.1 n hn nn
  obtain ⟨s,ns⟩ := (bk_stride w data hp.1 hp.2.1).1 n hn nn
  obtain ⟨_,_,ar,ps,xs⟩ := law n r s x hn nn nr ns nx
  obtain ⟨_,_,ar',ps',ys⟩ := bjt_column w hA hB hh hu hp fresh keep pa hn nn pn nr ns my
  have xy := (an_group w).cancel (an_swap w ((ag_rows w am_refl
    (am_congr w ps ps' am_refl am_refl) am_refl).mp xs)) (an_swap w ys)
    (am_congr w ar ar' am_refl am_refl)
  exact am_move w am_one_left am_refl am_refl xy

#print axioms bjt_shift
#print axioms bjt_stable
#print axioms bjt_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
