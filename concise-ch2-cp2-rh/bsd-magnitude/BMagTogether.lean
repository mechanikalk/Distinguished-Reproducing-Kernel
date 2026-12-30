import BMagSigns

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

/-- Even allowing a different choice of sign at each endpoint,
    the two double totals cannot eventually pass the square test
    between them at every magnification. At twice the requested
    scale, a bound on the negative total and on the signed total
    would also bound the positive total at the requested scale. -/
theorem bmag_together (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (large : ¬ BSzFlat Q e o (BSmSize Q e o F)) (thin : BOThin Q e o F) :
    ¬ (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
      ∃ c, rc_count Q e o c ∧
        ∀ n u v x y r, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o c n →
          BOTotal Q e o (fun i z => BNpPart Q e o F i i z) n u →
          BOTotal Q e o (fun i z => BNpPart Q e o (BNpFlip Q o F) i i z) n v →
          am_mul Q e o k u x → am_mul Q e o k v y → am_mul Q e o n n r →
          Box Q e o x r ∨ Box Q e o y r) := by
  intro either
  let U := fun i z => BNpPart Q e o F i i z
  let V := fun i z => BNpPart Q e o (BNpFlip Q o F) i i z
  have up : BOData Q e o U := bmag_part_data w data
  have down : BOData Q e o V := bmag_part_data w (bnp_flip w data)
  apply (bmag_signs w data large thin).1
  refine bmag_flat w up (fun _ _ _ _ => bnp_count w) ?_
  intro k hk nk
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,pk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have nj := aq_live w pk (ri_two_live w two) nk
  obtain ⟨a,ha,early⟩ := thin j hj nj
  obtain ⟨b,hb,late⟩ := either j hj nj
  obtain ⟨c,hc,after⟩ := bb_middle_after w ha hb
  refine ⟨c,hc,?_⟩
  intro n u t r hn nn cn pos ku sq
  obtain ⟨an',bn,_⟩ := after n cn
  obtain ⟨s,read⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  obtain ⟨v,neg⟩ := (bo_sum_data w (bo_sum_data w down)).1 n hn nn
  obtain ⟨x,ju,_⟩ := am_total w (cd_axis w hj) u
  obtain ⟨y,jv,_⟩ := am_total w (cd_axis w hj) v
  have hr := count_mul w hn hn sq
  refine bb_middle_half w two hk pk (bo_signed w (bo_sum_data w up) pos) hr ku ju ?_
  intro m rr
  rcases late n u v x y r hn nn bn pos neg ju jv sq with small|small
  · exact be_extent w ⟨r,hr,rr⟩ small
  obtain ⟨z,js,_⟩ := am_total w (cd_axis w hj) s
  have sv := bk_sum (F := BOScan Q e o F o) w (bo_sum_data w down) (bo_sum_data w up)
    (fun _ _ _ _ _ _ => bk_sum (F := F) w down up
      (fun _ _ _ _ hi ni ix iz iy => (bmag_parts w data hi ni ix iy iz).1)) read neg pos
  exact be_plus w (early n s z r hn nn an' read js sq) small (ag_distrib w sv js jv ju) rr

#print axioms bmag_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
