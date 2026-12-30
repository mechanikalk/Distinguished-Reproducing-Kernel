import BCnAdjacent
import BCnEnlarge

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- If |4 k S| ≤ l, then |k(n+1)·2S| ≤ nl. -/
theorem bcn_lead (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e i) (four : am_mul Q e o i i p)
    (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (nb : IntrinsicSum Q n e b) (hl : rc_count Q e o l)
    (hk : rc_count Q e o k) (pk : am_mul Q e o p k m)
    (hs : Whole Q e o s) (ss : IntrinsicSum Q s s t)
    (bt : am_mul Q e o b t u) (ku : am_mul Q e o k u x)
    (ms : am_mul Q e o m s y) (ln : am_mul Q e o l n r)
    (small : Box Q e o y l) : Box Q e o x r := by
  have hi := rc_succ (count_one w) two
  have hb := rc_succ hn nb
  obtain ⟨N,_,in'⟩ := cd_mul w hi hn
  obtain ⟨P,_,ir⟩ := cd_mul w hi (count_mul w hl hn ln)
  obtain ⟨R,_,bl⟩ := cd_mul w hb hl
  have bN := bds_harmonic_add w (bo_inside w) (be_pos w hn nz) nb
    ((ri_double w two).mp in')
  have large := be_mono w hl bN (aq_comm w bl (cd_axis w hl)) (packet_commute w in' ln ir)
  obtain ⟨z,ks,_⟩ := am_total w (cd_axis w hk) s
  obtain ⟨f,iz,_⟩ := am_total w (cd_axis w hi) z
  obtain ⟨v,by',_⟩ := am_total w (cd_axis w hb) y
  have iy := bhc_assoc w four iz (bhc_assoc w pk ks ms)
  have kt := packet_commute w ((ri_double w two).mpr ss) ks iz
  have bf := packet_commute w kt bt ku
  have ix := packet_commute w bf iy by'
  exact be_drop w hi (ri_two_live w two) (count_mul w hl hn ln)
    (whole_mul w (.inl hk) (whole_mul w (.inl hb) (whole_add w hs hs ss) bt) ku) ix ir
    (be_extent w large (bq_box_mul w (be_self w hb) small by' bl))

#print axioms bcn_lead
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
