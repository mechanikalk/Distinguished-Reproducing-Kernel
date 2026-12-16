import AxisBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


theorem scalar_dec (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y) :
    x=y ∨ x≠y := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨b,h⟩ := op.solve p.origin rx ry
  have rb := ((op.vertical p.origin).mpr h).axes.2.1
  rcases p.split rb with zero|live
  · obtain rfl := p.pin zero
    exact .inl (op.single p.origin (op.plus_zero rx p.origin) h)
  exact .inr fun eq => live (op.cancel p.origin (eq.symm ▸ h) (op.plus_zero rx p.origin) ▸ p.origin)

theorem other_half (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (h : UnitFactor Q e f b) (sq : Times Q e f b b c) :
    ∃ a, UnitFactor Q e f a ∧ Times Q e f a a c ∧ a≠b := by
  obtain ⟨u,bu,unit⟩ := h
  have op := Seed.moves p.incidence p.moves
  obtain ⟨j,neg⟩ := op.solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨fj,jj⟩ := antipode_data p neg
  obtain ⟨a,jb⟩ := p.product fj.1 bu.radial
  obtain ⟨v,uj⟩ := p.product bu.1 fj.1
  have av := fj.product p bu jb uj
  have norm := product_rectangle p ab jb (ab uj) jj unit (p.unit_left (.inl rfl))
  refine ⟨a,⟨_,av,norm⟩,product_rectangle p ab jb jb jj sq (p.unit_left (product_axis sq)),?_⟩
  intro eq
  subst a
  have nb : ¬ Origin Q b := by
    intro zero
    obtain rfl := p.pin zero
    exact p.unit ((p.incidence.rays.single unit (p.times_zero_left bu.1)).symm ▸ p.origin)
  have je := p.cancel_right nb jb (p.unit_left bu.radial)
  exact Polar.clean p anc e ((Cycle.edge_square p anc (adjoint_unit p) (p.unit_left (.inl rfl))).mpr (je ▸ neg))

open Release in
theorem escape_site {S : X → Prop} (fs : FiniteSites S) (inh : ∃ a, S a)
    (R : X → X → Prop)
    (single : ∀ x y z, R x z → R y z → x=y)
    (twins : ∀ a, S a → ∃ b c, R a b ∧ R a c ∧ b≠c)
    (check : ∀ x y a, R a x → S y → x=y ∨ x≠y) :
    ∃ a b, S a ∧ R a b ∧ ¬ S b := by
  obtain ⟨a,ha⟩ := inh
  obtain ⟨b,_,ab,_,_⟩ := twins a ha
  have mem {x y} (xy : R x y) : (¬ S y) ∨ S y := by
    rcases fs.find (fun z => y=z) (fun z hz => check y z x xy hz) with ⟨z,hz,rfl⟩|none
    · exact .inr hz
    exact .inl (fun sy => none y sy rfl)
  rcases mem ab with out|inside
  · exact ⟨a,b,ha,ab,out⟩
  let T := fun x y => R x y ∧ y≠b
  have step : ∀ x, S x → (∃ y, S y ∧ T x y) ∨ (∃ y, R x y ∧ ¬ S y) := by
    intro x hx
    obtain ⟨y,z,xy,xz,ne⟩ := twins x hx
    have good : ∃ y, T x y := by
      rcases check y b x xy inside with eq|diff
      · exact ⟨z,xz,fun e => ne (eq.trans e.symm)⟩
      exact ⟨y,xy,diff⟩
    obtain ⟨v,xv⟩ := good
    rcases mem xv.1 with out|sv
    · exact .inr ⟨v,xv.1,out⟩
    exact .inl ⟨v,sv,xv⟩
  let P := fun x => ∃ y, S y ∧ T x y
  let W := fun x => ∃ y, R x y ∧ ¬ S y
  have cover : ∀ U, FiniteSites U → (∀ x, U x → S x) →
      (∀ x, U x → P x) ∨ (∃ x, S x ∧ W x) := by
    intro U fu
    refine fu (fun A => (∀ x, A x → S x) →
      (∀ x, A x → P x) ∨ (∃ x, S x ∧ W x)) (fun _ => .inl fun _ h => h.elim) ?_
    intro A x ih _ sub
    have sx := sub x (.inr rfl)
    rcases step x sx with keep|out
    · rcases ih (fun y hy => sub y (.inl hy)) with all|done
      · exact .inl fun y h => h.elim (all y) fun eq => eq.symm ▸ keep
      exact .inr done
    exact .inr ⟨x,sx,out⟩
  rcases cover S fs (fun _ h => h) with all|⟨x,hx,y,xy,out⟩
  · obtain ⟨x,_,_,bad⟩ := fs.onto T all (fun x y z _ _ h k => single x y z h.1 k.1) b inside
    exact False.elim (bad rfl)
  exact ⟨x,y,hx,xy,out⟩

#print axioms scalar_dec
#print axioms other_half
#print axioms escape_site
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
