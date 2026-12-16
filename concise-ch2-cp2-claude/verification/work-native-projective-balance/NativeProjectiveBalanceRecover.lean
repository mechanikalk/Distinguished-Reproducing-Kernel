import NativeProjectiveBalanceLift

/-! Conversely, any coherent partial table conserves the two-spread transfer. A present reference cell is enough for the one-sided column condition. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem input_value (d : Input K e f o) (k : K x y z)
    (g : Projective.pairing (KernelEdges K) e x y a)
    (ex : Plus (KernelEdges K) e f e a b)
    (bb : Times (KernelEdges K) e f b b j) (jb : Times (KernelEdges K) e f j b c) : z=c :=
  (scan_value d.1.spine g ex bb jb).mp (d.sound.value _ _ _ k)

theorem input_conserves (d : Input K e f o) : Conserves K e f o := by
  have p := d.1.spine
  refine ⟨e,?_⟩
  intro x y l z k
  obtain ⟨g,m⟩ := (equal_iff_frame d.1).mp l
  obtain ⟨b,r,hx,_⟩ := form_value p true x x
  have nb := compact_live p d.sound.anchor hx
  obtain ⟨u,ux,ex⟩ := id hx
  have hy : Projective.form (KernelEdges K) e true y y b := ⟨_,(m _).mp ux,ex⟩
  obtain ⟨_,bb⟩ := p.product r r
  obtain ⟨_,jb⟩ := p.product (product_axis bb) r
  exact (weight_iff d.1 g hx hy nb bb jb).mpr (input_value d k ux ((join_iff p).mp ex) bb jb)

theorem input_column (d : Input K e f o) (stop : K e e t) : Column K e f o := by
  have p := d.1.spine
  obtain ⟨_,_,_,two,sq,cu⟩ := diagonal_exists p
  obtain rfl := input_value d stop (p.unit_pair (.inl rfl)) two sq cu
  intro x rx z k
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) rx
  obtain ⟨_,m⟩ := p.product s.1 s.1
  obtain ⟨_,n⟩ := p.product (product_axis m) s.1
  exact ⟨_,stop,(reached_three d.1 d.sound.anchor two sq cu s m n).mpr
    (input_value d k (p.unit_pair rx) s m n)⟩

theorem balanced_iff : Balanced K e f o ↔ Input K e f o ∧ Local K ∧ ∃ t, K e e t :=
  ⟨fun h => ⟨h.input,h.1.2.1,h.1.stop⟩,fun ⟨d,l,_,k⟩ =>
    ⟨⟨d.1,l,input_column d k⟩,input_conserves d⟩⟩

theorem datum_balanced (d : Datum K e f o) : Balanced K e f o :=
  ⟨⟨datum_frame d,(local_iff d.spine).mpr (pencil_data_iff.mpr d).2.1,datum_column d⟩,
    input_conserves (rebuilds_iff.mpr d).input⟩

#print axioms input_value
#print axioms input_conserves
#print axioms input_column
#print axioms balanced_iff
#print axioms datum_balanced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
