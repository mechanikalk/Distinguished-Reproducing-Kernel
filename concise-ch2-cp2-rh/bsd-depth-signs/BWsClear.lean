import BMdReturn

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

/-- The same clearing can serve every divisor, the triple factors
    for the mean, and the comparison with the absolute entries. -/
theorem bws_clear (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (hn : rc_count Q e o n) :
    ∃ l r, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o n l ∧
      am_mul Q e o s l r ∧ rc_count Q e o r ∧ ¬ SameRow Q r o ∧
      BACovers Q e o n r ∧ BCnCovers Q e o n r := by
  obtain ⟨a,ha,na,mass⟩ := bcn_mass_cover w hn
  obtain ⟨b,hb,nb,all⟩ := count_common_multiple w hn
  obtain ⟨l,hl,ab⟩ := cd_mul w ha hb
  have nl := aq_live w ab na nb
  have cover : BACovers Q e o n l := fun d hd nd dn =>
    cd_trans w (all d hd nd dn) ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩
  obtain ⟨r,hr,sl⟩ := cd_mul w hs hl
  exact ⟨l,r,hl,nl,cover,sl,hr,aq_live w sl ns nl,(bmag_clears w hs sl cover (bo_inside w)).2,
    bcn_enlarge_cover w hl hs (aq_comm w sl (cd_axis w hl)) (bcn_enlarge_cover w ha hb ab mass)⟩

/-- The unit sum changes by exactly the change of clearing. -/
theorem bws_scale (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (cover : BACovers Q e o x l)
    (sl : am_mul Q e o s l r)
    (left : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BAOnes Q e) r) o x v) :
    am_mul Q e o s u v := by
  have hr := count_mul w hs hl sl
  have nr := aq_live w sl ns nl
  have all := (bmag_clears w hs sl cover (bo_inside w)).2
  have hu := (biv_seen w left (fun _ _ _ _ _ => bnp_count w)).1
  have hv := (biv_seen w right (fun _ _ _ _ _ => bnp_count w)).1
  obtain ⟨a,ha,lu⟩ := cd_mul w hl hu
  obtain ⟨y,_,sa⟩ := cd_mul w hs ha
  obtain ⟨b,_,su⟩ := cd_mul w hs hu
  obtain ⟨z,_,lv⟩ := cd_mul w hl hv
  have ru := am_compose w sl lu sa
  have lb := packet_commute w su lu sa
  have yz := biv_clear w hx
    ⟨hl,nl,hu,_,bnp_part w (ba_ones w) hl,bmag_ones w hl cover,left⟩
    ⟨hr,nr,hv,_,bnp_part w (ba_ones w) hr,bmag_ones w hr all,right⟩
    (aq_comm w ru (cd_axis w hu)) (aq_comm w lv (cd_axis w hv))
  exact am_move w su am_refl am_refl ((am_cancel w nl lb lv).mpr yz)

#print axioms bws_clear
#print axioms bws_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
