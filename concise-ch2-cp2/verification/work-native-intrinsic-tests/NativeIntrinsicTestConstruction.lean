import NativeIntrinsicTestPlane

/-! On the same incidence plane, either projection recovers both measurements and the same scalar graphs. The second axis is absent from the comparison between the two decodings. -/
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

structure PlaneRecovery (Q : X → X → Prop) (e f o : X) : Prop where
  arithmetic : PlaneArithmetic Q e f o
  quadrance : AntipodeArithmetic (RowQuadrance Q e f o) Q e f o
  spread : AntipodeArithmetic (RowSpread Q e f o) Q e f o
  actions : ∀ D, Transport (RowQuadrance Q e f o) D ↔ Transport (RowSpread Q e f o) D
  stable : ∀ A, RowGraph Q e f o A → Agree (TableReturn A) A
  retained : ∀ A, RowGraph Q e f o A → OriginTests A e f o
  measured : ∀ A D, RowGraph Q e f o A → Transport A D →
    ∀ {x y u v}, D x u → D y v → ∀ s q t, metric Q e s x y q t ↔ metric Q e s u v q t

theorem plane_recovery (g : PlaneTests Q e f o) : PlaneRecovery Q e f o := by
  have h := g.geometry
  have q : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  have t : RowGraph Q e f o (RowSpread Q e f o) := .inr fun _ _ _ => Iff.rfl
  exact ⟨h.arithmetic,antipode_decoder h q,antipode_decoder h t,graph_symmetries h q t,
    fun _ => projection_return h,fun _ a => origin_iff.mpr (graph_tests h a),
    fun _ _ a d _ _ _ _ => graph_metric h a d⟩

theorem plane_recovered : PlaneTests Q e f o ↔ PlaneRecovery Q e f o := by
  refine ⟨plane_recovery,fun g => ?_⟩
  have h := (g.retained (RowQuadrance Q e f o) (.inl (fun _ _ _ => Iff.rfl))).reading
  have k := reading_tests_iff.mp h
  exact plane_tests (graph_along k.1 k.2 g.quadrance.contact).1

theorem plane_change (h : PlaneTests Q e f o) (g : PlaneTests Q e i j)
    (k : RowGraph Q e i j A) : RowGraph Q e f o A := by
  have eq (x y q t : X) := (g.geometry.arithmetic.compact x y q t).trans
    (h.geometry.arithmetic.compact x y q t).symm
  exact k.imp (fun a x y z => (a x y z).trans (exists_congr fun _ => eq x y z _))
    (fun a x y z => (a x y z).trans (exists_congr fun _ => eq x y _ z))

theorem plane_decoding (h : PlaneTests Q e f o) (g : PlaneTests Q e i j)
    (k : RowGraph Q e i j A) : AntipodeArithmetic A Q e f o :=
  antipode_decoder h.geometry (plane_change h g k)

theorem plane_inverses (h : PlaneTests Q e f o) (g : PlaneTests Q e i j)
    (l : RowGraph Q e f o A) (r : RowGraph Q e i j B)
    (rx : Radial Q e x) (nx : ¬ Origin Q x) :
    ∃ y, InvertAntipode A x y ∧ InvertAntipode B y x ∧
      ∀ z, InvertAntipode A z x ∨ InvertAntipode B x z → z=y := by
  have a := antipode_decoder h.geometry l
  have b := plane_decoding h g r
  obtain ⟨y,_,_,xy,yx,u⟩ := h.geometry.arithmetic.inverse x rx nx
  exact ⟨y,(a.inverse _ _).mpr xy,(b.inverse _ _).mpr yx,fun z k =>
    u z (k.elim (fun s => .inr ((a.inverse _ _).mp s)) (fun s => .inl ((b.inverse _ _).mp s)))⟩

#print axioms PlaneRecovery
#print axioms plane_recovery
#print axioms plane_recovered
#print axioms plane_change
#print axioms plane_decoding
#print axioms plane_inverses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
