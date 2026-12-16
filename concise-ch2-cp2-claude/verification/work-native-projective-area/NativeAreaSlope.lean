import NativeAreaChart

/-! An implicit linear equation on probes. Eliminate its single unknown pairing by testing against the pole direction. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

theorem shift_add (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (sum : AddPoint Q e f x v u) (step : Pairing Q e f v y l)
    (top : NativeIncidenceDiagram.Shift Q e f u y s) : Plus Q e f h l s := by
  obtain ⟨hb,m,g,j⟩ := p.toPanel
  obtain ⟨_,a,b⟩ := base
  obtain ⟨_,c,d⟩ := top
  exact Gap.ungroup p b (m.gram_add g j hb sum a step c) d

/-- (hk)a = k(ha). -/
theorem shuffle (hk : Times Q e f h k l) (ha : Times Q e f h a x)
    (la : Times Q e f l a u) (kx : Times Q e f k x v) : u=v :=
  p.moves.mul_assoc p.reflection p.projection p.no_box (p.drawing_comm hk) ha la kx

/-- With x=h·a and h=1+x, the relation ℓ=ℓ·a+g forces ℓ=h·g. -/
theorem solve_slope (base : Plus Q e f e x h) (ha : Times Q e f h a x)
    (la : Times Q e f l a u) (step : Plus Q e f u g l) : Times Q e f h g l := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hl⟩ := m.product_exists r s base.1 step.1
  obtain ⟨_,hg⟩ := m.product_exists r s base.1 ((m.vertical ho).mpr step).axes.2.1
  obtain ⟨_,lx⟩ := m.product_exists r s step.1 (product_axis ha)
  obtain ⟨_,hu⟩ := m.product_exists r s base.1 (product_axis la)
  obtain rfl := shuffle p (p.drawing_comm la) (p.drawing_comm ha) (p.drawing_comm hu) lx
  have pre := m.right_dist r s hb base (m.one_times step.1) (p.drawing_comm lx) hl
  exact m.cancel ho (m.left_dist r s hb step hu hg hl) (m.commute ho pre) ▸ hg

/-- For each column, V = ℓ A + h W where ℓ is the reading of v at y. -/
def Slope (Q : X → X → Prop) (e f y h a w v : X) :=
  ∀ k l b c d u z, Pairing Q e f v y l → Pairing Q e f a k b →
    Pairing Q e f w k c → Pairing Q e f v k d →
    Times Q e f l b u → Times Q e f h c z → Plus Q e f u z d

theorem slope_pair (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (ax : Scale Q e f h a x) (v1 : Slope Q e f y h a w v)
    (kv : Pairing Q e f v y l) (kw : Pairing Q e f w y k)
    (hk : Times Q e f h k g) : Times Q e f h g l := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,pb,one⟩ := base
  obtain ⟨_,pa⟩ := m.pairing_exists r s a y
  obtain ⟨_,la⟩ := m.product_exists r s (gram_axis kv) (gram_axis pa)
  exact solve_slope p one (m.gram_scale r s hb ax pa pb) la
    (v1 _ _ _ _ _ _ _ kv pa kw kv la hk)

#print axioms Slope

#print axioms shift_add
#print axioms shuffle
#print axioms solve_slope
#print axioms slope_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
