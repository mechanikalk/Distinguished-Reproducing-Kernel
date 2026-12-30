import BGRule
import BJVisible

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

variable {A₀ B₀ : X → Prop}

theorem bm_rule (match' : ∀ x U, BJPoint Q e o c x U → (A₀ x ↔ B₀ x))
    {J₀ : X → X → Prop} (rule : BGRule Q e o n c A₀ J₀) :
    BGRule Q e o n c B₀ J₀ := by
  intro x U y V z Z pt other out bx by' bz
  exact rule x U y V z Z pt other out ((match' x U pt).mpr bx)
    ((match' y V other).mpr by') ((match' z Z out).mpr bz)

theorem bm_side (match' : ∀ x U, BJPoint Q e o c x U → (A₀ x ↔ B₀ x))
    (one : BGOne Q e o n j c A₀) : BGOne Q e o n j c B₀ := by
  obtain ⟨pt,an,bad,⟨z,Z,out,az,hit⟩,yes,all,unique⟩ := one
  refine ⟨pt,(match' n j pt).mp an,bad,⟨z,Z,out,(match' z Z out).mp az,hit⟩,
    bm_rule match' yes,bm_rule match' all,?_⟩
  intro J rule x U other bx
  exact unique J (bm_rule (fun a b atA => (match' a b atA).symm) rule)
    x U other ((match' x U other).mpr bx)

theorem bm_one (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (en : IntrinsicSum Q e n q)
    (rd : Aligned Q e d) (nd : ¬ SameRow Q d o)
    (qs : IntrinsicSum Q q s o) (one : BGOne Q e o n j c (BJTrace Q e o K L i p)) :
    BGOne Q e o n j c (BJGap Q e o C s d) := by
  refine bm_side ?_ one
  intro x U pt
  have eq := fun t => bj_change (t:=t) w kc lc hi hp pn seq en qs rd nd (zr_axis w pt.1)
  exact ⟨fun ⟨t,h,sq⟩ => ⟨t,(eq t).mpr h,sq⟩,fun ⟨t,h,sq⟩ => ⟨t,(eq t).mp h,sq⟩⟩

#print axioms bm_rule
#print axioms bm_side
#print axioms bm_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
