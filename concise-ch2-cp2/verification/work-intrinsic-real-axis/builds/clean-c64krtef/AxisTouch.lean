import AxisThin
import AxisLimit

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

theorem sample_axis (p : Spine Q e f o) (m : Mobile Q e f i)
    (pr : Printed Q e e U) (cof : CofinalAt Q e U z) : Radial Q e z := by
  obtain ⟨_,x,_,_,v,c⟩ := cof _ (pos_unit m) _ m.panel.mark_unit
  rcases c with eq|⟨_,_,_,_,sub,_⟩
  · exact eq ▸ printed_radial p (.inl rfl) pr v
  exact sub.1

/- Compatibility transfers an arbitrarily late observation back
   to every individual ball, even at the earliest mark. -/
theorem cofinal_touches (m : Mobile Q e f i) (good : Compatible Q e U)
    (rz : Radial Q e z) (cof : CofinalAt Q e U z) : Touches Q e U z := by
  intro j mj x a ux ra t pt no
  obtain ⟨_,pb,chain⟩ := close_chain m rz pt
  obtain ⟨n,_,mn,rn,small⟩ := radius_cofinal m pb
  obtain ⟨k,y,mk,nk,uy,yz⟩ := cof _ pb _ mn
  obtain ⟨_,rk,_⟩ := radius_exists m mk
  apply good _ _ mj mk _ _ _ _ ux uy ra rk
  rintro ⟨w,xw,yw⟩
  exact no ⟨w,xw,ball_reverse m pt (chain yz (small (radius_shrink m mn mk nk rn rk yw)))⟩

theorem end_cofinal (h : Basis.Basic Q e f i) (m : Mobile Q e f i)
    (pr : Printed Q e e U) (lim : End Q e U z) : CofinalAt Q e U z := by
  intro t pt j mj
  have late : Tail Q e (Later Q e j) := ⟨j,mj,fun _ _ b => b⟩
  obtain ⟨k,mk,jk,close⟩ := take_sample m (both_tails m late (at_end lim pt))
  obtain ⟨x,v⟩ := printed_samples h (reprint i pr) k mk
  exact ⟨k,x,mk,jk,v,close x v⟩

theorem contact_iff (h : Basis.Basic Q e f i) (p : Spine Q e f o)
    (anc : Anchor Q e) (m : Mobile Q e f i)
    (loc : ∀ z, SquareValue Q e f z → Located Q e z) :
    RealAxis.Contact Q e ↔ UnitStreams Q e := by
  constructor
  · intro test U pr fast
    obtain ⟨z,rz,tch⟩ := test U pr (speed_compatible h m pr fast)
    exact ⟨_,end_cofinal h m pr (touch_end h p anc m loc pr rz tch)⟩
  intro units U pr good
  obtain ⟨V,pv,speed,idx⟩ := thin h p anc m loc pr good
  obtain ⟨z,close⟩ := units V pv speed
  have rz := sample_axis p m pv close
  refine ⟨z,rz,cofinal_touches m good rz ?_⟩
  intro t pt n mn
  obtain ⟨j,x,mj,nj,v,near⟩ := close t pt n mn
  obtain ⟨k,mk,jk,uv⟩ := idx j mj
  exact ⟨k,x,mk,follow m nj jk,(uv x).mp v,near⟩

#print axioms sample_axis
#print axioms cofinal_touches
#print axioms end_cofinal
#print axioms contact_iff
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
