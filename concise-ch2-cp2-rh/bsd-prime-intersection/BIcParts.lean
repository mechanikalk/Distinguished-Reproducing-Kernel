import BIcBand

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

/-- At a fixed endpoint an intersection and its complement use the
    same input row and the same depth, even at mixed indices. -/
theorem bic_parts (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (path : BORepeat Q e o F i G)
    (hu : rc_count Q e o u)
    (rest : BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) F) i I)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (total : BOTotal Q e o G n x) (other : BOTotal Q e o I n y) :
    ∃ H z, BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) F) i H ∧
      BOTotal Q e o H n z ∧ IntrinsicSum Q z y x := by
  have test := bic_test w hu
  have left := bfs_keep w data test
  have right := bfs_keep w data (bfs_neg test)
  obtain ⟨H,part⟩ := bo_supply (F:=BFsKeep Q o (CountDvd Q e o u) F) (bo_layer w data path).1
  obtain ⟨z,hz⟩ := (bo_sum_data w (bo_sum_data w (bo_layer w left part).2)).1 n hn nn
  exact ⟨H,z,part,hz,bic_sum w data left right (bfs_add w data test) path part rest hn hz other total⟩

/-- On a globally bounded row a single length threshold works for
    every product and every endpoint, including those below the product. -/
theorem bic_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (bound : ∀ n z, rc_count Q e o n → BOTotal Q e o G n z → BEBox Q e o e r n z)
    (hk : rc_count Q e o k) :
    ∃ l, rc_count Q e o l ∧ ∀ j u H n z, BIcProduct Q e o t j u → Within Q e o l j →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      rc_count Q e o n → BOTotal Q e o H n z → BEBox Q e o k e n z := by
  obtain ⟨a,ha,rk⟩ := cd_mul w hr hk
  obtain ⟨l,hl,da⟩ := cd_mul w hd ha
  refine ⟨l,hl,?_⟩
  intro j u H n z prod lj more hn read
  obtain ⟨_,hu,nu⟩ := bic_data w prod
  obtain ⟨c,_,un⟩ := cd_mul w hu hn
  have nc := be_mono w hn (be_pos w hu nu) (am_one_right w (cd_axis w hn))
    (aq_comm w un (cd_axis w hn))
  have out := (bo_layer w (bfs_keep w (bu_data w (bu_law w hA hB hh)) (bic_test w hu)) more).2
  exact be_reduce w hr nr hk (count_one w) hn (bo_signed w (bo_sum_data w out) read) rk
    (am_one_right w (cd_axis w hr))
    (bic_length w hA hB hh hd nd ds gap path (count_one w) hr hn
      (fun m x hm _ => bound m x hm) prod ha (am_one_right w (cd_axis w ha)) da lj un more hn nc read)

/-- At each desired precision and minimum number of distinct primes,
    a single complementary sum suffices at each sufficiently late endpoint.
    The product and hence the row may change with the endpoint. -/
def BIcRest (Q : X → X → Prop) (e o A B h i t : X) : Prop :=
  ∀ k l, rc_count Q e o k → ¬ SameRow Q k o → rc_count Q e o l →
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ j u I y, BIcProduct Q e o t j u ∧ Within Q e o l j ∧ Within Q e o u n ∧
        BORepeat Q e o (BFsKeep Q o (fun v => ¬ CountDvd Q e o u v) (BUCoeff Q e o A B h)) i I ∧
        BOTotal Q e o I n y ∧ BEBox Q e o k e n y

#print axioms bic_parts
#print axioms bic_all
#print axioms BIcRest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
