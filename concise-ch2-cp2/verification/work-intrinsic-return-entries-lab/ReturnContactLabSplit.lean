import ReturnContactLabPin

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A single local test for a displacement. At the exceptional
contact k the identity turn suffices. All other contacts have a
positive transverse reading after the step and admit their own turn. -/
theorem rcl_split (base : cpx_base Q e o M) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) (r : pmv_keep Q e o D)
    (turn : ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b))
    (g : pmv_pair Q G G) (ek : G e k) (ke : Q k e) (xu : M x u) :
    (∃ t, Radial Q e t ∧ Q u t) ∨ x=k ∨
      (Q x e ∧ ∃ t a V, Radial Q f t ∧ Q u t ∧ pmv_turn Q V x a ∧ Radial Q e a) := by
  obtain ⟨_,ne,axis,_⟩ := ent_facts base
  rcases step.2.2 _ _ xu with xe|pos
  · right
    have b := pmv_bridge base.1 (pmv_axis r)
      (ge_off base.1 (pmv_live d (pmx_live base.1 step)) q) d
    rcases rcl_detect base.1 step q b d.1 u with ⟨t,rt,ut⟩|off
    · obtain ⟨a,V,p,ea,_⟩ := turn _ _ xu xe
      exact .inr ⟨xe,t,a,V,rt,ut,p,co_radial axis ne ea⟩
    have rx := rcl_pin base step q d r turn xu xe off
    have rk := co_radial axis ne (g.1.aligned ek)
    exact .inl (ent_pin base rx rk ((ent_cell base (base.1 _ _ xe)).mpr (base.1 _ _ ke)))
  exact .inl pos

/-- Recover the original displacement and a common turn from the
single-label alternative. No two contacts occur in the premise. -/
theorem rcl_restore (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q M) (oe : M o e)
    (q : sx_quiet Q e f) (g : pmv_pair Q G G) (ek : G e k) (ke : Q k e)
    (split : ∀ x u, M x u → (∃ t, Radial Q e t ∧ Q u t) ∨ x=k ∨
      (Q x e ∧ ∃ t a V, Radial Q f t ∧ Q u t ∧ pmv_turn Q V x a ∧ Radial Q e a)) :
    pmx_step Q e o M ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b) := by
  have step : pmx_step Q e o M := by
    refine ⟨m,oe,?_⟩
    intro x u xu
    rcases split _ _ xu with yes|eq|rest
    · exact .inr yes
    · exact .inl (eq.symm ▸ ke)
    exact .inl rest.1
  have part {x u : X} (xu : M x u) (xe : Q x e) :=
    (split _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ =>
      ((pmx_contact sym step q).2 _ _ xu).mp xe t rt ut)
  refine ⟨step,?_⟩
  intro x u xu xe
  rcases part xu xe with eq|⟨_,t,a,V,rt,ut,v,ra⟩
  · subst x
    have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
      by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
    have idk := pmv_turn_of ident (show k=k from rfl)
    refine ⟨k,Eq,idk,g.1.aligned ek,?_⟩
    intro _ y w yw ye off
    have eq := (part yw ye).resolve_right (fun ⟨_,t,_,_,rt,wt,_⟩ => off _ rt wt)
    subst y
    exact ⟨k,idk,g.1.aligned ek⟩
  exact ⟨a,V,v,⟨a,ra,fun _ => Iff.rfl⟩,fun off => (off t rt ut).elim⟩

#print axioms rcl_split
#print axioms rcl_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
