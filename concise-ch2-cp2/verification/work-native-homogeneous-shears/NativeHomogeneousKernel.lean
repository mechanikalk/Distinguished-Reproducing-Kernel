import NativeHomogeneousJoint

/-! Read an arbitrary comparison by transporting its entire probe profile to the unit column. The output and its reciprocal partner are defined without an exponent, a supplied field or a three-slot path. -/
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

def SpreadKernel (Q : X → X → Prop) (e f o x y z : X) :=
  ∃ u, Radial Q e u ∧ SameProbes Q x y u e ∧ GeometricOutput Q e f o u z

def SpreadPartner (Q : X → X → Prop) (e f o : X) :=
  ReverseValue Q e (SpreadKernel Q e f o)

theorem spread_kernel (g : MeasuredPlane Q e f o) :
    Agree (SpreadKernel Q e f o) (Dual Q e true) := by
  have d := measured_iff.mp g
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p anc).mp d.2
  have probe := dual_probes p true (fun _ _ _ => Iff.rfl)
  have axis {u} (ru : Radial Q e u) (w : X) :=
    (geometric_frame d ru w).trans (displaced_iff p c ru w)
  intro x y z
  constructor
  · rintro ⟨_,ru,k,t⟩
    exact (probe _ _ _ _ k z).mpr ((axis ru z).mp t)
  intro t
  obtain ⟨_,ru,k,_⟩ := pair_value p x y
  have m := (probe_equal p k (p.unit_pair ru)).mpr rfl
  exact ⟨_,ru,m,(axis ru z).mpr ((probe _ _ _ _ m z).mp t)⟩

theorem spread_reconstruct (g : MeasuredPlane Q e f o) :
    Reconstructs Q e f o (SpreadKernel Q e f o) :=
  direct_dual.mpr ⟨dual_tests_start.mp (measured_iff.mp g),spread_kernel g⟩

theorem spread_pair (g : MeasuredPlane Q e f o) :
    Partners (SpreadKernel Q e f o) (SpreadPartner Q e f o) e f o := by
  have d := measured_iff.mp g
  have h := d.1.geometry
  exact regenerate h.spine h.anchor ((dilation_abelian h.spine h.anchor).mp d.2)
    (spread_kernel g) (spread_reconstruct g).both.2.2

theorem spread_unique (g : MeasuredPlane Q e f o) (d : JointTest K e i j)
    (eq : Equivalent Q (KernelEdges K)) :
    o=j ∧ Agree K (SpreadKernel Q e f o) := by
  obtain ⟨origin,t⟩ := tests_unique (measured_iff.mp g) (joint_datum.mp d) eq
  exact ⟨origin,fun x y z => (t x y z).trans (spread_kernel g x y z).symm⟩

theorem spread_repeat (g : MeasuredPlane Q e f o) :
    let K := SpreadKernel Q e f o
    let P := KernelEdges K
    JointTest K e f o ∧ MeasuredPlane P e f o ∧ Equivalent Q P ∧
      Agree (SpreadKernel P e f o) K ∧ Agree (SpreadPartner P e f o) (SpreadPartner Q e f o) := by
  have d := joint_datum.mpr (spread_pair g).1
  have r := spread_reconstruct g
  have m := (joint_measured.mp d).incidence
  have u := (spread_unique m d (fun _ _ => Iff.rfl)).2
  exact ⟨d,m,r.both.1,fun x y z => (u x y z).symm,fun x y z =>
    ((spread_reconstruct m).both.2.2 x y z).trans
      (((r.both.1.dual e false) x y z).symm.trans (r.both.2.2 x y z).symm)⟩

#print axioms SpreadKernel
#print axioms SpreadPartner
#print axioms spread_kernel
#print axioms spread_reconstruct
#print axioms spread_pair
#print axioms spread_unique
#print axioms spread_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
