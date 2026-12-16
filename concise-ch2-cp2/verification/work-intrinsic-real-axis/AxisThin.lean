import AxisRate

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s d : X}

namespace RealAxis
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Halve the squared tolerance five times, entirely in the table.
   A common point up to double negation costs two halvings for the
   two displacements and one for an actual bound. There is still
   slack to produce the strict rational speed test. -/
theorem compatible_speed (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z) (pr : Printed Q e e U)
    (good : Compatible Q e U)
    (idx : ∀ {n j k}, Numeral Q e f n j → Numeral Q e f (refined n) k →
      ∀ x, V j x ↔ U k x) : FastGraph Q e V := by
  intro j l r mj ml mr jl jr x y vx vy k step
  obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
  obtain ⟨l',nl⟩ := (Basis.mark_iff_numeral h _).mp ml
  obtain ⟨r',nr⟩ := (Basis.mark_iff_numeral h _).mp mr
  obtain ⟨L,nL⟩ := h.number (refined l')
  obtain ⟨R,nR⟩ := h.number (refined r')
  have ux := (idx nl nL x).mp vx
  have uy := (idx nr nR y).mp vy
  have rx := word_ratio p m pr ux
  have ry := word_ratio p m pr uy
  have nk : Numeral Q e f n.succ k := ⟨j,nj,(m.panel.plus_iff _ _ _).mp step⟩
  obtain ⟨a,⟨k',next,inv⟩,pa⟩ := radius_exists m mj
  have eq := m.panel.moves.single p.origin ((m.panel.plus_iff _ _ _).mp next)
    ((m.panel.plus_iff _ _ _).mp step)
  subst k'
  have ka := (m.panel.inverse_iff _ _).mp inv
  obtain ⟨_,_,mn,ph,ha,ih⟩ := double_mark h p m nk pa ka
  obtain ⟨_,_,pn,pq,qh,iq⟩ := double_mark h p m mn ph ih
  obtain ⟨_,_,rn,prr,rq,ir⟩ := double_mark h p m pn pq iq
  obtain ⟨_,_,sn,ps,sr,is'⟩ := double_mark h p m rn prr ir
  obtain ⟨l₀,t,tn,_,ts,it⟩ := double_mark h p m sn ps is'
  change Numeral Q e f (refined n).succ l₀ at tn
  obtain ⟨w,nw,wl⟩ := tn
  have rt : Radius Q e w t :=
    ⟨_,(m.panel.plus_iff _ _ _).mpr wl,(m.panel.inverse_iff _ _).mpr it⟩
  have mark {u : X} {c : Nat} (nu : Numeral Q e f c u) :=
    (Basis.mark_iff_numeral h _).mpr ⟨_,nu⟩
  have lw := (Basis.later_iff h nw nL).mpr (refined_mono ((Basis.later_iff h nj nl).mp jl))
  have rw' := (Basis.later_iff h nw nR).mpr (refined_mono ((Basis.later_iff h nj nr).mp jr))
  have near := late_bound p anc m loc good (mark nw) rt ts sr rq (mark nL) (mark nR)
    lw rw' (sr_axis m rx) (sr_axis m ry) ux uy
  exact gap_speed h p anc m rx ry ph ha ka (radius_extend m (pos_rep m pq) qh near)

theorem thin (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z) (pr : Printed Q e e U)
    (good : Compatible Q e U) :
    ∃ V, Printed Q e e V ∧ FastGraph Q e V ∧
      ∀ j, Mark Q e j → ∃ k, Mark Q e k ∧ Later Q e j k ∧ ∀ x, V j x ↔ U k x := by
  obtain ⟨V,print,idx⟩ := refine_printed h pr
  refine ⟨V,print,compatible_speed h p anc m loc pr good idx,?_⟩
  intro j mj
  obtain ⟨n,nj⟩ := (Basis.mark_iff_numeral h _).mp mj
  obtain ⟨k,nk⟩ := h.number (refined n)
  exact ⟨k,(Basis.mark_iff_numeral h _).mpr ⟨_,nk⟩,
    (Basis.later_iff h nj nk).mpr (refined_le n),idx nj nk⟩

#print axioms compatible_speed
#print axioms thin
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
