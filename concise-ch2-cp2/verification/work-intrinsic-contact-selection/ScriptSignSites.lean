import PositiveEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

open Ordered ReversalAxis

/-- Collect the distinct multipliers of a finite sample on a live row.
    Each multiplier need only be a nonzero axial label. -/
theorem script_sign_sites (p : Spine Q e f o) (nx : ¬ Origin Q x)
    {S : X → Prop} (batch : Batch S)
    (axis : ∀ y, S y → ∃ a, (Radial Q e a ∧ ¬ Origin Q a) ∧ ProjectiveScale Q e a x y) :
    ∃ U, FiniteSites U ∧ (∀ c, U c → (Radial Q e c ∧ ¬ Origin Q c)) ∧
      ∀ c, U c ↔ ∃ y, S y ∧ ProjectiveScale Q e c x y := by
  let P := fun T : X → Prop => ∃ U, FiniteSites U ∧ (∀ c, U c → (Radial Q e c ∧ ¬ Origin Q c)) ∧
      ∀ c, U c ↔ ∃ y, T y ∧ ProjectiveScale Q e c x y
  obtain ⟨T,finite,eq⟩ := batch
  have image : (∀ y, T y → S y) → P T := by
    refine finite (fun A => (∀ y, A y → S y) → P A) ?_ ?_
    · intro _
      exact ⟨_,FiniteSites.empty,fun _ h => h.elim,fun _ =>
        ⟨fun h => h.elim,fun ex => ex.elim (fun _ h => h.1.elim)⟩⟩
    intro A y ih sub
    obtain ⟨U,fu,live,read⟩ := ih (fun z hz => sub z (.inl hz))
    obtain ⟨b,hb,byx⟩ := axis y (sub y (.inr rfl))
    have extend : ∃ V, FiniteSites V ∧ ∀ c, V c ↔ U c ∨ c=b := by
      rcases fu.find (fun a => a=b) (fun a ha => scalar_dec p (live a ha).1 hb.1)
        with ⟨a,ha,rfl⟩|none
      · exact ⟨U,fu,fun c => ⟨Or.inl,fun h => h.elim id (fun z => z.symm ▸ ha)⟩⟩
      exact ⟨_,fu.insert (x:=b) (fun h => none b h rfl),fun _ => Iff.rfl⟩
    obtain ⟨V,fv,m⟩ := extend
    refine ⟨V,fv,fun c hc => ((m c).mp hc).elim (live c) (fun z => z.symm ▸ hb),?_⟩
    intro c
    refine (m c).trans ?_
    constructor
    · rintro (old|rfl)
      · obtain ⟨z,hz,gz⟩ := (read c).mp old
        exact ⟨z,.inl hz,gz⟩
      exact ⟨y,.inr rfl,byx⟩
    rintro ⟨z,hz|rfl,gz⟩
    · exact .inl ((read c).mpr ⟨z,hz,gz⟩)
    exact .inr (ordered_scale_unique p nx gz byx (fun _ => Iff.rfl))
  obtain ⟨U,f,h,g⟩ := image (fun y => (eq y).mpr)
  exact ⟨U,f,h,fun c => (g c).trans (exists_congr fun y => and_congr (eq y).symm Iff.rfl)⟩

/-- Every nonempty finite set of live scalars has a square root
    outside that set when every radial label has a square root.
    The two roots over each site have opposite signs. -/
theorem script_sign_fresh (p : Spine Q e f o) (ab : Abelian Q e f)
    (halves : ∀ c, Radial Q e c → ∃ b, Times Q e f b b c)
    {S : X → Prop} (fs : FiniteSites S) (inh : ∃ c, S c)
    (live : ∀ c, S c → Radial Q e c ∧ ¬ Origin Q c) :
    ∃ c b, S c ∧ Times Q e f b b c ∧ ¬ Origin Q b ∧ ¬ S b := by
  have twins (c : X) (hc : S c) :
      ∃ b a, Times Q e f b b c ∧ Times Q e f a a c ∧ b≠a := by
    obtain ⟨b,bb⟩ := halves c (live c hc).1
    have nb := Temperature.live_right p bb (live c hc).2
    obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
      (product_axes bb).1 (zero_axis p.origin)
    have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
    obtain ⟨_,aa⟩ := p.product ra ra
    have eq := (ordered_heat_square_sign p ab bb aa).mpr (.inr neg)
    exact ⟨b,a,bb,eq.symm ▸ aa,fun same => nb (p.double_zero ⟨_,p.origin,same.symm ▸ neg⟩)⟩
  obtain ⟨c,b,hc,bb,fresh⟩ := escape_site fs inh (fun c b => Times Q e f b b c)
    (fun _ _ _ h k => p.incidence.rays.single h k) twins
    (fun _ _ _ h hy => scalar_dec p (product_axes h).1 (live _ hy).1)
  exact ⟨c,b,hc,bb,Temperature.live_right p bb (live c hc).2,fresh⟩

#print axioms script_sign_sites
#print axioms script_sign_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
