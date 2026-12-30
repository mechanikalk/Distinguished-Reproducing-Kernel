import BFsPrime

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

/-- Once t contains all factors through n the two scans use exactly
    the original entries. The cutoff may be arbitrary. -/
theorem bfs_prefix (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (cover : BACovers Q e o n t)
    (l : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x)
    (r : BOTotal Q e o G n y) : SameRow Q x y := by
  refine bo_prefix w am_refl ?_ l r am_refl
  intro a b u v _ _ an ab left right
  refine bo_prefix w am_refl ?_ left right ab
  intro c d i j hc nc ca cd ci dj
  have yes : BFsInside Q e o t c := fun _ _ pc =>
    cd_trans w pc (cover c hc nc (within_trans w ca an))
  exact data.2.2 c d i j hc nc cd (ci.resolve_right (fun bad => bad.1 yes)).2 dj

/-- The eventual bound on G is equivalent to a single cutoff for
    all supports covering the endpoint being measured. Each individual
    support has its own bound by bfs_order. -/
theorem bfs_uniform (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BOThin Q e o G ↔
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧
        ∀ n t x y z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
          rc_count Q e o t → ¬ SameRow Q t o → BACovers Q e o n t →
          BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n x →
          am_mul Q e o m x y → am_mul Q e o n n z → Box Q e o y z := by
  constructor
  · intro thin m hm nm
    obtain ⟨b,hb,all⟩ := thin m hm nm
    refine ⟨b,hb,?_⟩
    intro n t x y z hn nn bn _ _ cover part mx sq
    obtain ⟨u,full⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
    obtain ⟨v,mu,_⟩ := am_total w (cd_axis w hm) u
    exact bo_box w (am_congr w mu mx am_refl (am_rev (bfs_prefix w data cover part full)))
      (all n u v z hn nn bn full mu sq)
  intro test m hm nm
  obtain ⟨b,hb,all⟩ := test m hm nm
  refine ⟨b,hb,?_⟩
  intro n x y z hn nn bn full mx sq
  obtain ⟨t,ht,nt,cover⟩ := count_common_multiple w hn
  have left := bfs_keep w data (bfs_inside w ht)
  obtain ⟨u,part⟩ := (bo_sum_data w (bo_sum_data w left)).1 n hn nn
  obtain ⟨v,mu,_⟩ := am_total w (cd_axis w hm) u
  exact bo_box w (am_congr w mu mx am_refl (bfs_prefix w data cover part full))
    (all n t u v z hn nn bn ht nt cover part mu sq)

#print axioms bfs_prefix
#print axioms bfs_uniform
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
