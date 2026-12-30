import BVuLast
import BInInsert
import BInPowers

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

/-- If the next proper entry has stopped at x, each further full
    pass adds exactly x at that index. The same induction identifies
    the addend and computes the accumulated signed entry. -/
theorem bvu_slope (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (base : G m a) (last : BInLast Q e o (BInPass Q e o G) m x)
    (walk : BORepeat Q e o G j H) (hit : H m b) (jx : am_mul Q e o j x y) :
    IntrinsicSum Q a y b := by
  have aux := bin_data w data
  have step := walk (fun i R => BOData Q e o R ∧
    (∃ U, BORepeat Q e o (BInPass Q e o G) i U ∧ BGeAdd Q e o R U (BODiv Q e o R)) ∧
    ∀ u v, R m u → am_mul Q e o i x v → IntrinsicSum Q a v u) (by
      intro i io
      refine ⟨data,⟨_,bo_begin io,fun _ _ _ _ => bin_add w data⟩,?_⟩
      intro u v mu ix
      exact (rc_add_zero w ((am_zero w ix).mpr (.inl io))).mpr
        (data.2.2 m m a u hm nm am_refl base mu)) (by
      rintro i l R ⟨src,⟨U,old,add⟩,ih⟩ il
      obtain ⟨hi,out⟩ := bo_layer w aux old
      have full := bo_repeat_data w src
      refine ⟨full,⟨_,bo_more old il,bpg_div_add w src out full add⟩,?_⟩
      intro u v mu lx
      obtain ⟨s,ms⟩ := src.1 m hm nm
      obtain ⟨t,mt⟩ := out.1 m hm nm
      obtain ⟨z,ix,_⟩ := am_total w (cd_axis w hi) x
      have sx := (ag_rows w am_refl ((bvu_last w aux hm nm last old).1 t mt) am_refl).mp
        (add m s t u hm nm ms mt mu)
      exact az_rotate w (ih s z ms ix) (ad_right w (an_group w) il ix am_one_left lx) sx)
  exact step.2.2 b y hit jx

/-- At p times the number of vertices, the increment is the number
    of available insertion positions. It is independent of the label. -/
theorem bvu_insert (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (unit : F e e) (fac : BBFactors Q e o F)
    (prime : CountPrime Q e o q) (hp : CountPrime Q e o p) (diff : ¬ SameRow Q q p)
    (path : BInStack Q e o F i G) (pow : rpow_at Q e o q i r)
    (pr : am_mul Q e o p r m) (il : IntrinsicSum Q i e l) :
    BInLast Q e o (BInPass Q e o G) m l := by
  obtain ⟨t,qt,last⟩ := bin_powers w src unit prime path
  have ht := (tally_input w ((multiplicity_power w prime qt q).1 am_refl)).1
  have miss : ¬ CountDvd Q e o p t := fun dvd =>
    (multiplicity_support w hp ((multiplicity_power w prime qt p).2 diff)).mp dvd am_refl
  have pt := am_move w pr am_refl (rpow_unique w pow qt) am_refl
  have hl := rc_succ (bin_layer w src path).1 il
  exact bin_insert w src fac path il hp ht miss pt last (am_one_right w (cd_axis w hl))

#print axioms bvu_slope
#print axioms bvu_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
