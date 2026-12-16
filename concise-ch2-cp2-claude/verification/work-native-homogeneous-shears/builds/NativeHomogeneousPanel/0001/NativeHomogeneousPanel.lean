import NativeHomogeneousBase

/-! Ordered area is invariant on shear paths in a commutative frame. A column at the origin can be collapsed and restored without that hypothesis. -/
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

theorem ShearPath.area (p : Spine Q e f o) (comm : Abelian Q e f)
    (path : ShearPath Q e x y u v) (g : Area Q e f x y z) : Area Q e f u v z := by
  have flat (w : X) : Area Q e f w w o := by
    obtain ⟨_,_,grid⟩ := p.cover w
    obtain ⟨_,ab⟩ := p.product grid.1 grid.2.1
    exact ⟨_,_,_,_,_,_,grid,grid,ab,comm ab,
      (Seed.moves p.incidence p.moves).plus_zero (product_axis ab) p.origin⟩
  exact path (fun a b => Area Q e f a b z)
    ⟨fun col r => area_shear_first p comm r col,
     fun col r => area_shear_second p comm r col,
     fun {a b} r => area_single p (flat a) r ▸ flat b⟩ g

theorem panel_sound (p : Spine Q e f o) (comm : Abelian Q e f)
    (step : PanelMove Q e f o a b c d) (ab : Times Q e f a b z) : Times Q e f c d z := by
  obtain ⟨_,_,_,_,gx,gy,gu,gv,path⟩ := step
  have ops := Seed.moves p.incidence p.moves
  have ar := (area_by_columns p gx gy ab (p.times_zero_left (zero_axis p.origin)) z).mpr
    (ops.commute p.origin (ops.plus_zero (product_axis ab) p.origin))
  exact (area_product_iff p _ _ _).mp ⟨_,_,_,p.origin,gu,gv,path.area p comm ar⟩

theorem panel_zero_column (p : Spine Q e f o) (x : X) : AlongColumn Q e o x x := by
  obtain ⟨_,_,g⟩ := p.cover x
  exact ⟨e,x,(p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨.inl rfl,_,_,_,_,g,p.unit_left g.1,p.unit_left g.2.1,g⟩,
    ((sum_laws p).reversible.zero p.origin x).1⟩

theorem shear_collapsed (p : Spine Q e f o)
    (l : x=o ∨ y=o) (r : u=o ∨ v=o) : ShearPath Q e x y u v := by
  intro S h g
  have diag : ∀ w, S w w := by
    intro w
    rcases l with rfl|rfl
    · exact h.flat (h.left (panel_zero_column p y) g)
    exact h.flat (h.right (panel_zero_column p x) g)
  rcases r with rfl|rfl
  · exact h.left (column_reverse p (panel_zero_column p v)) (diag v)
  exact h.right (column_reverse p (panel_zero_column p u)) (diag u)

theorem panel_flat (p : Spine Q e f o) (ra : Radial Q e a) (rb : Radial Q e b)
    (rc : Radial Q e c) (rd : Radial Q e d) (l : a=o ∨ b=o) (r : c=o ∨ d=o) :
    PanelMove Q e f o a b c d := by
  obtain ⟨y,gy⟩ := p.incidence.make p.moves (zero_axis p.origin) rb
  obtain ⟨v,gv⟩ := p.incidence.make p.moves (zero_axis p.origin) rd
  have zero {t w : X} (g : Grid Q e f o t w) (ht : t=o) : w=o :=
    p.incidence.strip _ _ _ p.origin (ht ▸ g)
  exact ⟨a,y,c,v,p.row_zero ra,gy,p.row_zero rc,gv,
    shear_collapsed p (l.imp_right (zero gy)) (r.imp_right (zero gv))⟩

#print axioms ShearPath.area
#print axioms panel_sound
#print axioms panel_zero_column
#print axioms shear_collapsed
#print axioms panel_flat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
