import NativeRechartCocycle

/-! Recover the second sign by reversing the direction of the chart correspondence. The definition uses the same label at the predecessor. No division is specified. -/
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

def Predecessor (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) (x y z : X) :=
  ((¬ ∃ u, RowChart Q e f o u y x) ∧ z=o) ∨
    ∃ u, RowChart Q e f o u y x ∧ K u y z

def ChartPartner (Q : X → X → Prop) (e f o : X) :=
  Predecessor Q e f o (ChartVolume Q e f o)

theorem partner_domain (p : Spine Q e f o) (anc : Anchor Q e)
    (h : PointShift Q o y v o) (x : X) :
    (∃ u, RowChart Q e f o u y x) ↔ ¬ Q x v :=
  (exists_congr fun _ => chart_companion p h _ _).trans (row_domain p anc x v)

variable (t : ChartTest Q e f o)
include t

theorem volume_total (x y : X) : AxisValue Q e (ChartVolume Q e f o x y) := by
  obtain ⟨_,r,h,d⟩ := compact_value t.1.spine x y
  have l := chart_dual t.start
  exact ⟨_,r,(l _ _ _).mpr h,fun _ v => d _ ((l _ _ _).mp v)⟩

theorem partner_inverse (h : PointShift Q o y v o) (g : ChartVolume Q e f o x v a) (z : X) :
    ChartPartner Q e f o x y z ↔
      ((Origin Q a ∧ Origin Q z) ∨ CentreMul Q e f o a z e) := by
  have p := t.1.spine
  have b := t.1.anchor
  have ax := (chart_dual t.start _ _ _).mp g
  have k := compact_zero p b ax
  have dom := partner_domain p b h x
  have inv {u z : X} (r : RowChart Q e f o u y x) (l : ChartVolume Q e f o u y z) :=
    (chart_inverse t r h l g).2
  constructor
  · rintro (⟨n,rfl⟩|⟨_,d,l⟩)
    · exact .inl ⟨fun w j => n (dom.mpr (fun hit => (k.mpr hit) w j)),p.origin⟩
    exact .inr (inv d l)
  rintro (⟨ha,hz⟩|r)
  · exact .inl ⟨fun d => dom.mp d (k.mp ha),p.pin hz⟩
  have na : ¬ Origin Q a := by
    intro bad
    have m := (motion_product p _ _ _).mp r
    obtain rfl := p.pin bad
    exact p.unit ((p.incidence.rays.single m (p.times_zero_left (product_axes m).2)).symm ▸ p.origin)
  obtain ⟨u,d⟩ := dom.mpr (fun l => na (k.mpr l))
  obtain ⟨_,_,l,_⟩ := volume_total t u y
  have eq := cancel_factor p.incidence.rays na ((motion_product p _ _ _).mp (inv d l))
    ((motion_product p _ _ _).mp r)
  exact .inr ⟨u,d,eq ▸ l⟩

theorem chart_partner : Agree (ChartPartner Q e f o) (Dual Q e false) := by
  intro x y z
  have p := t.1.spine
  obtain ⟨v,h⟩ := (sum_laws p).reversible.onto y o
  obtain ⟨_,_,g,_⟩ := volume_total t x v
  have link := partner_inverse t ((point_shift p _ _ _).mpr h) g z
  refine link.trans ?_
  obtain ⟨c,k,m⟩ := (chart_dual t.start _ _ _).mp g
  obtain ⟨_,_,s,_⟩ := form_value p false x y
  have u := other_shift p h s k
  constructor
  · intro r
    exact ⟨c,u ▸ s,_,m,r.imp_right (centre_mul p _ _ _).mp⟩
  rintro ⟨a,left,w⟩
  obtain ⟨_,b,j⟩ := (show ∃ d, Cube Q e a d ∧
    ((Origin Q d ∧ Origin Q z) ∨ Projective.inverse Q e d z) from w)
  have eq := other_shift p h left k
  have val := compact_single p ((chart_dual t.start _ _ _).mp g) ⟨_,k,eq ▸ b⟩
  exact val.symm ▸ j.imp_right (centre_mul p _ _ _).mpr

#print axioms Predecessor
#print axioms ChartPartner
#print axioms partner_domain
#print axioms volume_total
#print axioms partner_inverse
#print axioms chart_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
