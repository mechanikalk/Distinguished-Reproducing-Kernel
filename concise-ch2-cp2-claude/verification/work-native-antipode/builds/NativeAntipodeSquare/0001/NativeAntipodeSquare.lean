import NativeAntipodeBalance

/-! An antipodal ratio can be realized at the origin. The factor on the left cancels only after the opposite squares have been compared. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable {d h : X}
variable (p : Spine Q e f o)
include p

theorem square_switch (comm : ∀ z, Times Q e f d h z → Times Q e f h d z)
    (dd : Times Q e f d d v) (vh : Times Q e f v h k) : Times Q e f h v k := by
  obtain ⟨_,dh⟩ := p.product (product_axes dd).1 (product_axes vh).2
  have hd := comm _ dh
  exact mul_chain p hd dd (p.associate dh hd (mul_chain p dd dh vh))

theorem square_cancel (rh : ¬Origin Q h) (hh : Times Q e f h h u)
    (dd : Times Q e f d d v) (comm : ∀ z, Times Q e f d h z → Times Q e f h d z)
    (hw : Times Q e f h w l) (lh : Times Q e f l h c) (gap : Plus Q e f u c v)
    (ew : Plus Q e f e w z) : Times Q e f z u v := by
  have r := (product_axes hh).1
  obtain ⟨_,hz⟩ := p.product r ew.1
  have ha := p.left_dist ew (p.unit_right r) hw hz
  obtain ⟨_,bh⟩ := p.product (product_axis hz) r
  obtain rfl := p.incidence.single p.moves (p.right_dist ha hh lh bh) gap
  obtain ⟨_,vh⟩ := p.product (product_axis bh) r
  have hv := square_switch p comm dd vh
  obtain ⟨_,zu⟩ := p.product ew.1 (product_axis hh)
  have eq := cancel_factor p.incidence.rays rh (mul_chain p hz zu (mul_chain p bh hh vh)) hv
  exact eq ▸ zu

theorem antipode_scale (xx : Projective.pairing Q e x x n) (hn : Plus Q e f h n e)
    (en : Plus Q e f e n d) (adj : Adjoint Q e f h h) (nh : ¬Origin Q h)
    (hh : Times Q e f h h u) (dd : Times Q e f d d v) :
    ∃ z k, Projective.form Q e true z z k ∧ Times Q e f k u v := by
  obtain ⟨w,s⟩ := sum_full p x x
  have m := Seed.moves p.incidence p.moves
  obtain ⟨b,nn⟩ := m.sum_exists p.origin xx.1 xx.1
  obtain ⟨c,bb⟩ := m.sum_exists p.origin nn.1 nn.1
  have right := add_second p s xx xx nn
  have ww := add_first p s right right bb
  obtain ⟨_,M,mo,mh⟩ := p.normalize adj.1 nh
  obtain ⟨z,mz⟩ := M.onto w
  have sc := move_scale p M mo mh mz
  obtain ⟨a,ra,zz,_⟩ := pair_value p z z
  obtain ⟨_,ha⟩ := p.product adj.1 ra
  have lhs := scaled_norm p adj sc zz ww ha
  obtain ⟨k,ea⟩ := m.sum_exists p.origin (.inl rfl) ra
  obtain ⟨gap,comm⟩ := opposite_squares p hn en nn bb hh dd
  exact ⟨z,k,⟨a,zz,(p.incidence.projective_plus p.moves _ _ _).mpr ea⟩,
    square_cancel p nh hh dd comm ha lhs gap ea⟩

#print axioms square_switch
#print axioms square_cancel
#print axioms antipode_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
