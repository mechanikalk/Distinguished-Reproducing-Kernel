import NativeProjectiveBalanceCharacterization

/-! Find the stopping point by inverting two spread transports. Even when no such label is stored, the endpoint exists and is unique under the frame hypotheses alone. -/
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

def Walk (K : X → X → X → Prop) (e f o x y z : X) :=
  ∃ a t, Test K e o x y a ∧ Reached K e f o a z t ∧ Transfer K e f o e f t e

def Admits (K : X → X → X → Prop) (e f o : X) :=
  Frame K e f o ∧ ∀ x y z, K x y z → Walk K e f o x y z

theorem transfer_stop (d : Frame K e f o)
    (two : Plus (KernelEdges K) e f e e h)
    (sq : Times (KernelEdges K) e f h h i) (cu : Times (KernelEdges K) e f i h t) :
    Transfer K e f o e f z e ↔ z=t := by
  have p := d.spine
  obtain ⟨g,m⟩ := right_axes p
  have u := p.unit_pair (x:=e) (.inl rfl)
  have ee := p.unit_left (x:=e) (.inl rfl)
  have nz : ¬ Origin (KernelEdges K) h :=
    fun z => p.unit (anisotropic p (adjoint_unit p) (adjoint_unit p) ee ee two z).1
  have hx : Projective.form (KernelEdges K) e true e e h :=
    ⟨_,u,(join_iff p).mpr two⟩
  have hy : Projective.form (KernelEdges K) e true f f h :=
    ⟨_,(m _).mp u,(join_iff p).mpr two⟩
  exact weight_iff d g hx hy nz sq cu

theorem endpoint (d : Frame K e f o) :
    ∃ t, Transfer K e f o e f t e ∧ ∀ z, Transfer K e f o e f z e → z=t := by
  obtain ⟨_,_,t,two,sq,cu⟩ := diagonal_exists d.spine
  exact ⟨t,(transfer_stop d two sq cu).mpr rfl,fun _ => (transfer_stop d two sq cu).mp⟩

theorem walk_value (d : Frame K e f o) (anc : Anchor (KernelEdges K) e)
    (g : Projective.pairing (KernelEdges K) e x y a)
    (ex : Plus (KernelEdges K) e f e a b)
    (bb : Times (KernelEdges K) e f b b j) (jb : Times (KernelEdges K) e f j b c) :
    Walk K e f o x y z ↔ z=c := by
  obtain ⟨_,_,t,two,sq,cu⟩ := diagonal_exists d.spine
  constructor
  · rintro ⟨_,_,s,r,l⟩
    obtain rfl := pair_unique d.spine (d.test_iff.mp s) g
    obtain rfl := (transfer_stop d two sq cu).mp l
    exact (reached_three d anc two sq cu ex bb jb).mp r
  · exact fun h => ⟨_,_,d.test g,(reached_three d anc two sq cu ex bb jb).mpr h,
      (transfer_stop d two sq cu).mpr rfl⟩

theorem walk_scan (d : Frame K e f o) (anc : Anchor (KernelEdges K) e) :
    Agree (Walk K e f o) (Scan (KernelEdges K) e) := by
  intro x y z
  have p := d.spine
  obtain ⟨_,r,g,_⟩ := pair_value p x y
  obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (.inl rfl) r
  obtain ⟨_,m⟩ := p.product s.1 s.1
  obtain ⟨_,n⟩ := p.product (product_axis m) s.1
  exact (walk_value d anc g s m n).trans (scan_value p g s m n).symm

#print axioms Walk
#print axioms Admits
#print axioms transfer_stop
#print axioms endpoint
#print axioms walk_value
#print axioms walk_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
