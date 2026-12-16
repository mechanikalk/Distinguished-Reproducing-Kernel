import NativeHomogeneousPanel
import NativeHomogeneousBalance

/-! Shears alone reduce two columns to an axial point and the exact second frame point. Commutativity enters only in the area interpretation. -/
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

def Strip (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e z ∧ ShearPath Q e x y z f

theorem strip_diagonal (p : Spine Q e f o) (gx : Grid Q e f a o x) (gy : Grid Q e f o d y) :
    ∃ z, Strip Q e f x y z := by
  have ro := zero_axis (e:=e) p.origin
  rcases p.split gy.2.1 with hd|nd
  · obtain rfl := p.pin hd
    exact ⟨_,ro,shear_collapsed p (.inr (p.incidence.strip _ _ _ p.origin gy)) (.inl rfl)⟩
  obtain ⟨_,_,_,dl,ld,_⟩ := p.two_sided_inverse gy.2.1 nd
  obtain ⟨z,da⟩ := p.product gy.2.1 gx.1
  have gz := p.row_zero (product_axis da)
  have gf := p.incidence.mark p.origin
  have ee := p.unit_left (show Radial Q e e from .inl rfl)
  obtain ⟨_,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin gf.2.1 ro
  obtain ⟨_,gn⟩ := p.incidence.make p.moves ro
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  refine ⟨z,gz.1,fun _ h g => ?_⟩
  exact (balance_turn p (p.unit_left gz.1) ee ee ee gz gf gz gn neg h).mpr
    ((balance_turn p da ld dl ld gx gy gz gn neg h).mp g)

theorem strip_horizontal (p : Spine Q e f o) (gx : Grid Q e f a o x) (gy : Grid Q e f c d y) :
    ∃ z, Strip Q e f x y z := by
  have ro := zero_axis (e:=e) p.origin
  rcases p.split gx.1 with ha|na
  · obtain rfl := p.pin ha
    exact ⟨_,ro,shear_collapsed p (.inl (p.incidence.strip _ _ _ p.origin gx)) (.inl rfl)⟩
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,rk,ka,_⟩ := p.divide_right gx.1 na gy.1
  obtain ⟨_,gv⟩ := p.incidence.make p.moves ro gy.2.1
  have restore := balance_along p gv gx gy ka (p.times_zero_right rk)
    (ops.commute p.origin (ops.plus_zero gy.1 p.origin)) (ops.plus_zero gy.2.1 p.origin)
  obtain ⟨_,r,path⟩ := strip_diagonal p gx gv
  exact ⟨_,r,fun _ h g => path _ h (h.right (column_reverse p restore) g)⟩

theorem strip_pivot (p : Spine Q e f o) (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (nd : ¬ Origin Q d) : ∃ z, Strip Q e f x y z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,rk,kd,_⟩ := p.divide_right gy.2.1 nd gx.2.1
  obtain ⟨_,kc⟩ := p.product rk gy.1
  obtain ⟨_,s⟩ := ops.solve p.origin (product_axis kc) gx.1
  have gu := p.row_zero ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  have restore := balance_along p gu gy gx kc kd (ops.commute p.origin s)
    (ops.commute p.origin (ops.plus_zero gx.2.1 p.origin))
  obtain ⟨_,r,path⟩ := strip_horizontal p gu gy
  exact ⟨_,r,fun _ h g => path _ h (h.left (column_reverse p restore) g)⟩

theorem strip_total (p : Spine Q e f o) (x y : X) : ∃ z, Strip Q e f x y z := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  rcases p.split gx.2.1 with hb|nb
  · exact strip_horizontal p (p.pin hb ▸ gx) gy
  rcases p.split gy.2.1 with hd|nd
  · obtain rfl := p.pin hd
    have ops := Seed.moves p.incidence p.moves
    obtain ⟨_,s⟩ := ops.sum_exists p.origin gy.1 gx.1
    obtain ⟨_,gv⟩ := p.incidence.make p.moves s.1 gx.2.1
    have step := balance_along p gy gx gv (p.unit_left gx.1) (p.unit_left gx.2.1)
      s (ops.commute p.origin (ops.plus_zero gx.2.1 p.origin))
    obtain ⟨_,r,path⟩ := strip_pivot p gx gv nb
    exact ⟨_,r,fun _ h g => path _ h (h.right step g)⟩
  exact strip_pivot p gx gy nd

theorem shear_reflect (p : Spine Q e f o) (path : ShearPath Q e x y u v) :
    ShearPath Q e u v x y := by
  intro S h s
  exact path (fun a b => S a b → S x y)
    ⟨fun col g l => g (h.left (column_reverse p col) l),
     fun col g l => g (h.right (column_reverse p col) l),
     fun g l => g (h.flat l)⟩ (fun g => g) s

theorem strip_iff (p : Spine Q e f o) (comm : Abelian Q e f) : Agree (Strip Q e f) (Area Q e f) := by
  intro x y z
  have sound {w} (g : Strip Q e f x y w) : Area Q e f x y w := by
    have ops := Seed.moves p.incidence p.moves
    have base := (area_by_columns p (p.row_zero g.1) (p.incidence.mark p.origin)
      (p.unit_right g.1) (p.times_zero_left (zero_axis p.origin)) w).mpr
        (ops.commute p.origin (ops.plus_zero g.1 p.origin))
    exact (shear_reflect p g.2).area p comm base
  refine ⟨sound,fun ar => ?_⟩
  obtain ⟨_,g⟩ := strip_total p x y
  exact area_single p (sound g) ar ▸ g

#print axioms Strip
#print axioms strip_diagonal
#print axioms strip_horizontal
#print axioms strip_pivot
#print axioms strip_total
#print axioms shear_reflect
#print axioms strip_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
