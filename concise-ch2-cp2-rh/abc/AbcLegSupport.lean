import AbcSecondLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n r s t u v x y z : X}

/-- Squaring preserves the prime images of each leg. Among the factors
    of the two legs, a, b and c already contribute to the original radical. -/
theorem abc_leg_support (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (plus : IntrinsicSum Q a c l) (bl : am_mul Q e o b l x)
    (ac : am_mul Q e o a c t) (dt : am_mul Q e o d t y)
    (xx : am_mul Q e o x x i) (yy : am_mul Q e o y y j)
    (zz : am_mul Q e o z z k) (hz : rc_count Q e o z)
    (out : AbcPoint Q e o i j k m s) (rl : am_mul Q e o r l u)
    (du : am_mul Q e o d u v) (vz : am_mul Q e o v z h) : CountDvd Q e o s h := by
  obtain ⟨ha,hb,_,_,_,sum,⟨_,ab,tc⟩,rad⟩ := point
  obtain ⟨hi,hj,_,_,_,_,⟨_,ij,ik⟩,lifted⟩ := out
  have hc := count_add w ha hb sum
  have hd := count_add w (count_one w) (count_one w) two
  have hl := count_add w ha hc plus
  have hx := count_mul w hb hl bl
  have ht := count_mul w ha hc ac
  have hy := count_mul w hd ht dt
  have hu := count_mul w rad.1 hl rl
  have hv := count_mul w hd hu du
  refine (lifted.2 h (count_mul w hv hz vz)).mpr ?_
  intro p hp np cover pm
  have prime := (count_image_prime w hp np).mpr cover
  have vh : CountDvd Q e o v h := ⟨z,hz,vz⟩
  have uh := cd_trans w (show CountDvd Q e o u v from
    ⟨d,hd,aq_comm w du (cd_axis w hu)⟩) vh
  have rh := cd_trans w (show CountDvd Q e o r u from ⟨l,hl,rl⟩) uh
  have original : CountDvd Q e o p a ∨ CountDvd Q e o p b ∨ CountDvd Q e o p c →
      CountDvd Q e o p h := by
    intro hit
    have pn := (abc_support_product w ha hb hc ab tc prime).mpr hit
    exact cd_trans w ((rad.2 r rad.1).mp (cd_self w rad.1) p hp np cover pn) rh
  rcases (abc_support_product w hi hj (count_mul w hz hz zz) ij ik prime).mp pm with pi|pj|pk
  · have px := (count_euclid w prime hx hx xx pi).elim (fun hit => hit) (fun hit => hit)
    rcases count_euclid w prime hb hl bl px with pb|pl
    · exact original (.inr (.inl pb))
    exact cd_trans w (cd_trans w pl ⟨r,rad.1,aq_comm w rl (cd_axis w hl)⟩) uh
  · have py := (count_euclid w prime hy hy yy pj).elim (fun hit => hit) (fun hit => hit)
    rcases count_euclid w prime hd ht dt py with pd|pt
    · exact cd_trans w (cd_trans w pd ⟨u,hu,du⟩) vh
    rcases count_euclid w prime ha hc ac pt with pa|pc
    · exact original (.inl pa)
    exact original (.inr (.inr pc))
  have pz := (count_euclid w prime hz hz zz pk).elim (fun hit => hit) (fun hit => hit)
  exact cd_trans w pz ⟨v,hv,aq_comm w vz (cd_axis w hz)⟩

#print axioms abc_leg_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
