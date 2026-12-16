import AxisBranch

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


open Release
variable {S : X → Prop}

/-- Convert a finite history to distinct second coordinates. This only
    tests equality on the recovered axis. No selection of rows is needed. -/
theorem axis_list (p : Spine Q e f o) (batch : Batch S)
    (axis : ∀ x, S x → ∃ c, UnitFactor Q e f c ∧ Grid Q e f o c x) :
    ∃ U, FiniteSites U ∧ (∀ c, U c → UnitFactor Q e f c) ∧
      ∀ c, U c ↔ ∃ x, S x ∧ Grid Q e f o c x := by
  let P := fun T : X → Prop => ∃ U, FiniteSites U ∧ (∀ c, U c → UnitFactor Q e f c) ∧
      ∀ c, U c ↔ ∃ x, T x ∧ Grid Q e f o c x
  obtain ⟨T,finite,eq⟩ := batch
  have image : (∀ x, T x → S x) → P T := by
    refine finite (fun A => (∀ x, A x → S x) → P A) ?_ ?_
    · intro _
      exact ⟨_,FiniteSites.empty,fun _ h => h.elim,fun _ =>
        ⟨fun h => h.elim,fun ⟨_,h,_⟩ => h.elim⟩⟩
    intro A a ih sub
    obtain ⟨U,fu,unit,read⟩ := ih (fun x hx => sub x (.inl hx))
    obtain ⟨b,hb,gb⟩ := axis a (sub a (.inr rfl))
    have extend : ∃ V, FiniteSites V ∧ ∀ c, V c ↔ U c ∨ c=b := by
      rcases fu.find (fun x => x=b) (fun x hx => scalar_dec p (unit x hx).radial hb.radial)
        with ⟨x,hx,rfl⟩|none
      · exact ⟨U,fu,fun c => ⟨Or.inl,fun h => h.elim id (fun z => z.symm ▸ hx)⟩⟩
      exact ⟨_,fu.insert (x:=b) (fun h => none b h rfl),fun _ => Iff.rfl⟩
    obtain ⟨V,fv,m⟩ := extend
    refine ⟨V,fv,fun c hc => ((m c).mp hc).elim (unit c) (fun z => z.symm ▸ hb),?_⟩
    intro c
    refine (m c).trans ?_
    constructor
    · rintro (old|rfl)
      · obtain ⟨x,hx,gx⟩ := (read c).mp old
        exact ⟨x,.inl hx,gx⟩
      exact ⟨a,.inr rfl,gb⟩
    rintro ⟨x,hx|rfl,gx⟩
    · exact .inl ((read c).mpr ⟨x,hx,gx⟩)
    exact .inr (p.incidence.coords p.moves gx gb (fun _ => Iff.rfl)).2
  obtain ⟨U,f,h,g⟩ := image (fun x => (eq x).mpr)
  exact ⟨U,f,h,fun c => (g c).trans (exists_congr fun x => and_congr (eq x).symm Iff.rfl)⟩

theorem fresh_scalar (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (halves : ∀ c, UnitFactor Q e f c → ∃ b, UnitFactor Q e f b ∧ Times Q e f b b c)
    (fs : FiniteSites S) (inh : ∃ c, S c) (unit : ∀ c, S c → UnitFactor Q e f c) :
    ∃ c b, S c ∧ (UnitFactor Q e f b ∧ Times Q e f b b c) ∧ ¬ S b := by
  refine escape_site fs inh (fun c b => UnitFactor Q e f b ∧ Times Q e f b b c)
    (fun _ _ _ h k => p.incidence.rays.single h.2 k.2) ?_
    (fun _ _ _ h hy => scalar_dec p h.1.radial (unit _ hy).radial)
  intro c hc
  obtain ⟨b,hb,bb⟩ := halves c (unit c hc)
  obtain ⟨a,ha,aa,ne⟩ := other_half p anc ab hb bb
  exact ⟨a,b,⟨ha,aa⟩,⟨hb,bb⟩,ne⟩

#print axioms axis_list
#print axioms fresh_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
