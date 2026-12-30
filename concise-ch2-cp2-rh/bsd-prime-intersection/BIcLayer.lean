import BIcSplit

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

/-- The total at a given layer agrees for every presentation of
    that layer. This includes the empty prefix. -/
theorem bic_same (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o I)
    (eq : BOAgree Q e o F I)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o I i H)
    (l : BOTotal Q e o G n x) (r : BOTotal Q e o H n y) : SameRow Q x y :=
  bo_forward w (bo_sum_data w (bo_layer w out right).2)
    ((bo_sum_iff w (bo_layer w src left).2 (bo_layer w out right).2).mpr
      ((bo_layers w src out left right am_refl).mpr eq)) l r

/-- First split the original indices, then pass every summand the
    same number of times. The old total equals the cut plus the new
    intersection for *any* presentations of the three layers. -/
theorem bic_sum (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o R) (out : BOData Q e o S)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      R n x → S n y → F n z → IntrinsicSum Q x y z)
    (orig : BORepeat Q e o F i G) (cut : BORepeat Q e o R i H)
    (more : BORepeat Q e o S i I)
    (hn : rc_count Q e o n)
    (hx : BOTotal Q e o H n x) (hy : BOTotal Q e o I n y) (hz : BOTotal Q e o G n z) :
    IntrinsicSum Q x y z := by
  obtain ⟨V,W,first,second,sum⟩ := bfs_sum (G:=F) w mid out add orig
  have left := (bo_layer w mid first).2
  have right := (bo_layer w out second).2
  obtain ⟨a,la⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨b,rb⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  have ax := bic_same w mid mid (fun n _ _ h nh => mid.2.2 n n _ _ h nh am_refl) first cut la hx
  have by' := bic_same w out out (fun n _ _ h nh => out.2.2 n n _ _ h nh am_refl) second more rb hy
  exact (ag_rows w ax by' am_refl).mp
    (bpg_total_add w left right (bo_layer w src orig).2 sum n a b z hn la rb hz)

/-- Peeling a fresh prime from an intersection uses exactly the
    original prime reading. The earlier prime factors remain in place. -/
theorem bic_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hu : rc_count Q e o u) (hp : CountPrime Q e o p) (fresh : ¬ CountDvd Q e o p u)
    (keep : ¬ CountDvd Q e o p h) (pu : am_mul Q e o p u v)
    (pa : BUCoeff Q e o A B h p a)
    (orig : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i G)
    (more : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) i H) :
    ∃ I, BOData Q e o G ∧ BOData Q e o I ∧ BEFilter Q e o p a G I ∧
      ∀ n x y z, rc_count Q e o n → BOTotal Q e o G n x →
        BOTotal Q e o I n y → BOTotal Q e o H n z → IntrinsicSum Q y z x := by
  have data := bu_data w (bu_law w hA hB hh)
  have ha := data.2.1 p a hp.1 hp.2.1 pa
  have ok := bic_test w hu
  have src := bfs_keep w data ok
  have mid := bfs_keep w (bsp_cut_data w data hp) ok
  have out := bfs_keep w data (bic_test w (count_mul w hp.1 hu pu))
  have rel := bfs_filter w hp ha ok (bic_stable w hu hp fresh) (bfs_column w hA hB hh hp keep pa).2
  obtain ⟨I,cut,filt⟩ := be_walk w src mid hp.1 hp.2.1 ha rel orig
  exact ⟨I,(bo_layer w src orig).2,(bo_layer w mid cut).2,filt,fun _ _ _ _ hn hx hy hz =>
    bic_sum w src mid out (bic_add w data hu hp fresh pu) orig cut more hn hy hz hx⟩

#print axioms bic_same
#print axioms bic_sum
#print axioms bic_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
