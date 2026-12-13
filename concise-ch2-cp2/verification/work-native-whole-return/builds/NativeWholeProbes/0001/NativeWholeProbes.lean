import NativeCompleteBook

/-! Identity dilations read the incidence itself. Testing at two fixed perpendicular live points determines every image up to its row. -/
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

variable {D : X → X → Prop}

theorem probe_bridge (d : ProbeSymmetry Q D) : Bridge Q Q D := by
  refine ⟨d.1,d.2.1,?_⟩
  intro x y u v r s
  have k := d.2.2 r s Eq (identity_dilation Q)
  constructor
  · intro edge
    obtain ⟨_,rfl,g⟩ := k.mp ⟨_,rfl,edge⟩
    exact g
  intro edge
  obtain ⟨_,rfl,g⟩ := k.mpr ⟨_,rfl,edge⟩
  exact g

theorem probe_normal (p : Spine Q e f o) (a : Anchor Q e) (d : ProbeSymmetry Q D)
    (ex : D e x) : Normal Q x :=
  normal_image (probe_bridge d) ex (normal_axes p a).1

theorem normal_probe (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (nx : Normal Q x) : ∃ D, ProbeSymmetry Q D ∧ D e x := by
  obtain ⟨D,b,k,d,xb,rb,_⟩ := pairing_moves p a c x
  obtain ⟨M,m,_,_,eb,keep⟩ := phase p a c rb
    (axial_normal p rb (normal_image d xb nx))
  have first : Transport (Projective.pairing Q e) M :=
    ⟨m.left,m.right,fun r s => keep _ _ _ _ r s⟩
  have last : Transport (Projective.pairing Q e) (Reverse D) :=
    ⟨k.2.1,k.1,fun r s z => (k.2.2 r s z).symm⟩
  exact ⟨_,(probe_symmetry_iff p).mpr (label_chain first last),b,eb,xb⟩

theorem probe_pencil (p : Spine Q e f o) (nx : ¬ Origin Q x)
    (h : SameProbes Q u x v x) : Same Q x u v := by
  obtain ⟨_,_,r,_⟩ := pair_value p u x
  have s := (probe_pair p h _).mp r
  intro t rt
  obtain ⟨_,g⟩ := radial_scale p nx rt
  exact (r.2 _ t g).symm.trans (s.2 _ t g)

theorem probe_pin_live (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (r : Same Q x o y) (d : ProbeSymmetry Q D) (xx : D x x) (yy : D y y)
    (uv : D u v) : SameRow Q u v := by
  have cross : ¬ Aligned Q x y := fun k =>
    p.own_probe ny ((p.aligned_probe nx ny k _ _).mp r)
  exact p.separates nx ny cross _ _ (probe_pencil p nx (d.2.2 uv xx))
    (probe_pencil p ny (d.2.2 uv yy))

theorem probe_pin (p : Spine Q e f o) (_a : Anchor Q e) (_c : Abelian Q e f)
    (nx : Normal Q x) (ny : Normal Q y) (r : Same Q x o y) (d : ProbeSymmetry Q D)
    (xx : D x x) (yy : D y y) (uv : D u v) : SameRow Q u v :=
  probe_pin_live p (normal_live p nx) (normal_live p ny) r d xx yy uv

#print axioms probe_bridge
#print axioms probe_normal
#print axioms normal_probe
#print axioms probe_pencil
#print axioms probe_pin_live
#print axioms probe_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
