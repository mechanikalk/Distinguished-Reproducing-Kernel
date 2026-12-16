import HistoryReturn

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- The compact Gram difference is represented by a norm square. -/
theorem gram (law : ReturnsAt K e f o)
    (a0 : Projective.form (Links K) e true x x a) (b0 : Projective.form (Links K) e true y y b)
    (c0 : Projective.form (Links K) e true x y c) (adj : Adjoint (Links K) e f c d)
    (cd : Times (Links K) e f c d u) (prod : Times (Links K) e f a b v) :
    NormBelow (Links K) e f u v := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  have g := factor_geometry (start_iff.mpr ((commute_presents p).mpr
    ⟨anc,(commute_abelian p).mpr ab⟩))
  obtain ⟨_,_,yx,_⟩ := form_value p true y x
  obtain rfl := adjoint_unique p adj (form_hermitian p c0 yx)
  exact represented_gap g (unit_central ab) a0 b0 c0 yx prod cd

/-- On an arbitrary pair the spread scales the diagonal product to the
    cross norm. -/
theorem gram_metric {q : X} (law : ReturnsAt K e f o)
    (meas : Projective.metric (Links K) e true x y q t) :
    ∃ a b c d u v, Projective.form (Links K) e true x x a ∧
      Projective.form (Links K) e true y y b ∧ Projective.form (Links K) e true x y c ∧
      Adjoint (Links K) e f c d ∧ Times (Links K) e f c d u ∧ Times (Links K) e f a b v ∧
      Times (Links K) e f t v u := by
  obtain ⟨p,anc,_,_⟩ := Release.geometry law
  obtain ⟨a,b,c,d,v,u,xx,yy,xy,yx,mul,_,cross,scale,_⟩ :=
    (read_gram p anc (A:=Projective.form (Links K) e true) (sign:=true)
      (fun _ _ _ => Iff.rfl) x y q t).mpr meas
  have times := p.incidence.projective_times p.moves
  have conv := fun l m n => (centre_mul p l m n).trans (times l m n)
  exact ⟨a,b,c,d,u,v,xx,yy,xy,form_hermitian p xy yx,
    (conv _ _ _).mp cross,(conv _ _ _).mp mul,(conv _ _ _).mp scale⟩

theorem gram_readings {q : X} (law : ReturnsAt K e f o)
    (meas : Projective.metric (Links K) e true x y q t) :
    SquareValue (Links K) e f q ∧ SquareValue (Links K) e f t ∧ Plus (Links K) e f t q e := by
  obtain ⟨p,anc,ab,_⟩ := Release.geometry law
  exact norm_compact p anc ab meas

#print axioms gram
#print axioms gram_metric
#print axioms gram_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
