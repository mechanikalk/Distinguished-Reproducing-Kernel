import NativeAreaGram

/-! The same two area ratios recover both projective metrics on their exact domains. The complement equation is derived by adding the two scaled areas. -/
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

theorem gram_iff (s : Bool) (x y q t : X) : GramAreas Q e f s x y q t ↔ metric Q e s x y q t := by
  apply Iff.trans _ (Generation.measure_iff p s x y q t)
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,xx,yy,xy,yx,g,j,diag,nd,cross,area,dq,dt⟩
    have uv := (area_product_iff p _ _ _).mp diag
    have ab := (area_product_iff p _ _ _).mp cross
    have td := (area_product_iff p _ _ _).mp dt
    have sub := (area_by_columns p g j uv ab _).mp area
    exact ⟨_,_,_,_,_,_,xx,yy,(p.times_iff _ _ _).mpr uv,nd,xy,yx,(p.times_iff _ _ _).mpr ab,
      (p.times_iff _ _ _).mpr td,(p.plus_iff _ _ _).mpr
        ((normalise p td ((area_product_iff p _ _ _).mp dq) nd).mp sub)⟩
  · rintro ⟨_,_,_,_,_,_,xx,yy,uv,nd,xy,yx,ab,td,sum⟩
    obtain ⟨_,m,r,u⟩ := p.toPanel
    obtain ⟨_,g⟩ := m.make _ _ uv.1 ab.1
    obtain ⟨_,j⟩ := m.make _ _ ab.2.1 uv.2.1
    obtain ⟨_,qd⟩ := m.product_exists r u sum.2.1 td.2.1
    have diag := (p.times_iff _ _ _).mp uv
    have cross := (p.times_iff _ _ _).mp ab
    have dt := (p.times_iff _ _ _).mp td
    have sub := (normalise p dt qd nd).mpr ((p.plus_iff _ _ _).mp sum)
    exact ⟨_,_,_,_,_,_,_,_,_,xx,yy,xy,yx,g,j,(area_product_iff p _ _ _).mpr diag,nd,
      (area_product_iff p _ _ _).mpr cross,(area_by_columns p g j diag cross _).mpr sub,
      (area_product_iff p _ _ _).mpr qd,(area_product_iff p _ _ _).mpr dt⟩

theorem gram_quadrance (s : Bool) : Agree (AreaQuadrance Q e f s) (quadrance Q e s) :=
  fun _ _ _ => exists_congr fun _ => gram_iff p s _ _ _ _

theorem gram_spread (s : Bool) : Agree (AreaSpread Q e f s) (spread Q e s) :=
  fun _ _ _ => exists_congr fun _ => gram_iff p s _ _ _ _

theorem complement {s : Bool} (g : GramAreas Q e f s x y q t) : AreaSum Q e f t q e := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sum⟩ :=
    (Generation.measure_iff p s x y q t).mpr ((gram_iff p s x y q t).mp g)
  exact (area_sum_iff p _ _ _).mpr ((p.plus_iff _ _ _).mp sum)

#print axioms gram_iff
#print axioms gram_quadrance
#print axioms gram_spread
#print axioms complement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
