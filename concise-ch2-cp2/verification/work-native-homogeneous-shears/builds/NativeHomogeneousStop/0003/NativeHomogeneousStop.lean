import NativeHomogeneousMeasure
import NativeHomogeneousFold

/-! The origin-to-unit and transverse spreads determine a single stop by two shear transports. No exponent appears in the stop test. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable {h : X}

def TransferStop (Q : X → X → Prop) (e f o z : X) :=
  ∃ s t w, ShearSpread Q e f o o e s ∧ ShearSpread Q e f o e f t ∧
    PanelMove Q e f o z s w e ∧ PanelMove Q e f o w t e e

theorem panel_product (p : Spine Q e f o) (c : Abelian Q e f) :
    PanelMove Q e f o x y z e ↔ Times Q e f x y z := by
  refine ⟨fun step => ?_,fun mul => panel_left p (c mul)⟩
  obtain ⟨_,_,_,_,gx,gy,gz,_,_⟩ := id step
  obtain ⟨_,mul⟩ := p.product gx.1 gy.2.1
  exact p.incidence.rays.single (panel_sound p c step mul) (p.unit_right gz.1) ▸ mul

theorem transferStop_iff (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (two : Plus Q e f e e h) (sq : Times Q e f h h i) (cu : Times Q e f i h t) :
    TransferStop Q e f o z ↔ z=t := by
  obtain ⟨ef,same⟩ := right_axes p
  have ee := p.unit_form two
  have ff : Projective.form Q e true f f h := ⟨_,(same _).mp (p.unit_pair (.inl rfl)),
    (p.incidence.projective_plus p.moves _ _ _).mpr two⟩
  have spread (x y v : X) : ShearSpread Q e f o x y v ↔ Projective.spread Q e true x y v :=
    exists_congr fun q => shear_metric p a c (row_factor p a) x y q v
  have base (s : X) := (spread o e s).trans (base_spread p a ee)
  have side (r : X) := (spread e f r).trans (zero_spread p a ef ee ff sq)
  constructor
  · rintro ⟨s,r,w,bs,sr,first,last⟩
    have live {x y} (m : Times Q e f x y e) :=
      (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr m) p.unit).2
    have hs := (base s).mp bs
    have ir := (side r).mp sr
    obtain rfl := p.cancel_right (live ir) ((panel_product p c).mp last) ir
    exact p.cancel_right (live hs) ((panel_product p c).mp first) (p.inverse_undo_right hs cu)
  rintro rfl
  have nh := compact_live p a ee
  obtain ⟨s,_,_,hs,_⟩ := p.two_sided_inverse two.1 nh
  obtain ⟨r,_,_,ir,_⟩ := p.two_sided_inverse (product_axis sq) (p.product_nonzero nh nh sq)
  exact ⟨s,r,i,(base s).mpr hs,(side r).mpr ir,
    panel_left p (c (p.inverse_undo_right hs cu)),panel_left p (c ir)⟩

theorem transferStop_exists (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f) :
    ∃ t, TransferStop Q e f o t ∧ ∀ z, TransferStop Q e f o z → z=t := by
  obtain ⟨_,_,t,two,sq,cu⟩ := diagonal_exists p
  exact ⟨t,(transferStop_iff p a c two sq cu).mpr rfl,fun _ => (transferStop_iff p a c two sq cu).mp⟩

#print axioms TransferStop
#print axioms panel_product
#print axioms transferStop_iff
#print axioms transferStop_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
