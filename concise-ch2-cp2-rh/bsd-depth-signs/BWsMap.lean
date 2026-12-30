import BWsPay
import BWsEntry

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

/-- At a first power the added unit cannot increase negative weight.
    At a higher power charge any increase against the preceding
    power in that very column, keeping the same clearing. -/
theorem bws_map (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hk : rc_count Q e o k)
    (big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → Within Q e o k p)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (left : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t F))) l d u)
    (right : BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o F)))) l d v) :
    Within Q e o v u ∨ ∃ j, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j n ∧
      BWsNext Q e o d j ∧ ∀ a b c r, BNpPart Q e o (BNpFlip Q o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o F)))) l j a →
        am_mul Q e o k u b → am_mul Q e o k v c → IntrinsicSum Q b a r → Within Q e o c r := by
  have hu := bnp_count w left
  have hv := bnp_count w right
  rcases hs_row_cases w v o with vo|nv
  · exact .inl ⟨u,hu,an_swap w ((rc_add_zero w vo).mpr am_refl)⟩
  obtain ⟨p,i,j,y,hp,pow,pj,power,ok,dy⟩ := bws_live_entry w right nv
  obtain ⟨hj,nj⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have out := bo_repeat_data w data
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w out ht nt)
  obtain ⟨x,dx⟩ := data.1 d hd nd
  obtain ⟨z,jz⟩ := out.1 j hj nj
  have hx := data.2.1 d x hd nd dx
  have hy := out.2.1 d y hd nd dy
  have hz := out.2.1 j z hj nj jz
  have xz := an_swap w (bv_power w data hp pow pj jz dx dy)
  have dl := cover d hd nd dn
  have first := bws_entry w src hd nd hl dl (.inl ⟨power,.inr ⟨ok,dx⟩⟩) left
  have last := bws_entry w dst hd nd hl dl (.inl ⟨power,.inr ⟨ok,dy⟩⟩) right
  rcases hs_row_cases w i o with io|ni
  · have je := (rpow_zero_iff w (cd_axis w hp.1) io).mp pow
    have unit : BODiv Q e o F e e := bo_initial w (cd_self w (count_one w)) one
    have ez := out.2.2 e j e z (count_one w) (am_one_live w) (am_rev je) unit jz
    exact .inl (bws_pay w hd nd hl hp.1 pj (count_one w) (be_pos w hp.1 hp.2.1)
      xz hx hy hz hu hv (rc_null am_refl) first last (.inl ⟨count_move w (count_one w) ez,am_refl⟩)
      am_one_left am_one_left ((rc_add_zero w am_refl).mpr am_refl))
  have jd : CountDvd Q e o j d := ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩
  have jn := within_trans w (divisor_within w hj nd jd) dn
  have keep : BSpAvoid Q e o t j := fun _ hq qj => ok _ hq (cd_trans w qj jd)
  refine .inr ⟨j,hj,nj,jn,⟨p,i,hp,pow,ni,pj⟩,?_⟩
  intro a b c r prev ku kv br
  have before := bws_entry w dst hj nj hl (cover j hj nj jn)
    (.inl ⟨⟨p,i,hp,pow,ni⟩,.inr ⟨keep,jz⟩⟩) prev
  exact bws_pay w hd nd hl hp.1 pj hk (big p hp (ok p hp ⟨j,hj,pj⟩))
    xz hx hy hz hu hv (bnp_count w prev) first last before ku kv br

#print axioms bws_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
