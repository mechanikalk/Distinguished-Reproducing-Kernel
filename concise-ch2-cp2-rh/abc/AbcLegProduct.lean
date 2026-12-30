import AbcLegSupport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n q r s t u v x y z : X}

/-- Multiplying h by the old quotient q restores the product of the
    three legs. Its square is the new endpoint, whose prime images
    therefore agree with those of h by the support comparison. -/
theorem abc_leg_product (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e d)
    (plus : IntrinsicSum Q a c l) (bl : am_mul Q e o b l x)
    (ac : am_mul Q e o a c t) (dt : am_mul Q e o d t y)
    (xx : am_mul Q e o x x i) (yy : am_mul Q e o y y j)
    (zz : am_mul Q e o z z k) (hz : rc_count Q e o z)
    (out : AbcPoint Q e o i j k m s) (rl : am_mul Q e o r l u)
    (du : am_mul Q e o d u v) (vz : am_mul Q e o v z h)
    (hq : rc_count Q e o q) (rq : am_mul Q e o r q n) :
    ∃ g, am_mul Q e o h q g ∧ am_mul Q e o g g m ∧ AbcRadical Q e o h s := by
  have sh := abc_leg_support w point two plus bl ac dt xx yy zz hz out rl du vz
  obtain ⟨ha,hb,_,_,_,sum,⟨_,ab,pc⟩,rad⟩ := point
  obtain ⟨_,_,_,_,_,_,⟨_,ij,ijk⟩,lifted⟩ := out
  have hc := count_add w ha hb sum
  have hd := count_add w (count_one w) (count_one w) two
  have hl := count_add w ha hc plus
  have hx := count_mul w hb hl bl
  have ht := count_mul w ha hc ac
  have hn := count_mul w rad.1 hq rq
  have hh := count_mul w (count_mul w hd (count_mul w rad.1 hl rl) du) hz vz
  obtain ⟨p,hp,ln⟩ := cd_mul w hl hn
  have tb := am_compose w (aq_comm w ac (cd_axis w hc)) ab (aq_comm w pc (cd_axis w hc))
  have xt := am_compose w (aq_comm w bl (cd_axis w hl)) (aq_comm w tb (cd_axis w hb)) ln
  have uq := am_compose w (aq_comm w rl (cd_axis w hl)) rq ln
  obtain ⟨j',hj',dp⟩ := cd_mul w hd hp
  have yx := am_compose w dt (aq_comm w xt (cd_axis w ht)) dp
  have xy := aq_comm w yx (cd_axis w hx)
  have vq := am_compose w du uq dp
  obtain ⟨g,hg,jz⟩ := cd_mul w hj' hz
  have hqg := am_compose w (aq_comm w vz (cd_axis w hz)) vq (aq_comm w jz (cd_axis w hz))
  have gg := aq_quad w (aq_quad w xx yy xy xy ij) zz jz jz ijk
  have hm : CountDvd Q e o h m :=
    cd_trans w (show CountDvd Q e o h g from ⟨q,hq,hqg⟩) ⟨g,hg,gg⟩
  refine ⟨g,hqg,gg,lifted.1,?_⟩
  intro a' ha'
  constructor
  · intro sa p' hp' np cover ph
    exact (lifted.2 a' ha').mp sa p' hp' np cover (cd_trans w ph hm)
  intro all
  refine (lifted.2 a' ha').mpr ?_
  intro p' hp' np cover pm
  exact all p' hp' np cover ((lifted.2 h hh).mp sh p' hp' np cover pm)

#print axioms abc_leg_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
