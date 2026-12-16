import ReturnEntryOverlap
import ReturnMotionLab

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

/-- A target is determined by retaining the positive entries of a
reading on the reference row under its column action. -/
def ent_keep (Q : X → X → Prop) (e o : X) (D : X → X → Prop) :=
  ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ ent_survives Q D H ∧
    ∀ z, (∀ u v, Chain H Q e u → J u v → Q z v) → z=a

theorem ent_axis (ek : Q e k) (r : ent_keep Q e o D) :
    ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
  intro a ra
  rcases r _ ra with eq|⟨H,J,p,_,pin⟩
  · exact .inl eq
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨z,iz⟩ := p.1.1 i
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have target := pin z (by
    rintro u v ⟨b,eb,bu⟩ uv
    have ib := (p.1.2.2 eb i).mp (total_aligned_flip (p.1.aligned ei))
    have same := ge_touch ib (p.2.2 ei kt ek) (p.2.2 eb kt ek)
    exact p.2.2 iz uv ((same u).mpr bu))
  subst a
  exact .inr ⟨_,_,pmv_join p p,i,ei,iz⟩

theorem ent_local (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (q : sx_quiet Q e f) (d : pmv_turn Q D f e) :
    ent_keep Q e o D ↔ pmv_keep Q e o D := by
  have out := ge_off sym (pmv_live d (pmx_live sym step)) q
  constructor
  · intro r a ra
    obtain ⟨k,ke⟩ := (pmx_contact sym step q).1
    have axis := ent_axis (sym _ _ ke) r
    rcases r a ra with eq|⟨H,J,p,alive,pin⟩
    · exact .inl eq
    have m := pmv_reflect sym axis out p
    refine .inr ⟨H,J,p,(ent_overlap (pmv_bridge sym axis out d) m).mp alive,?_⟩
    intro z hits
    apply pin z
    rintro u v ⟨i,ei,iu⟩ uv
    obtain ⟨k,ku⟩ := p.2.1.2.1 u
    exact hits _ _ ((m.2.2 ei ku).mpr iu) ⟨u,ku,uv⟩
  intro r a ra
  rcases r a ra with eq|⟨H,J,p,prod,pin⟩
  · exact .inl eq
  have m := pmv_reflect sym (pmv_axis r) out p
  refine .inr ⟨H,J,p,(ent_overlap (pmv_bridge sym (pmv_axis r) out d) m).mpr prod,?_⟩
  intro z hits
  apply pin z
  rintro t v et ⟨u,tu,uv⟩
  obtain ⟨i,ei⟩ := p.1.1 e
  exact hits u v ⟨i,ei,p.2.2 ei tu et⟩ uv

def ent_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ pmx_step Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ ent_keep Q e o D ∧
    ∀ x u, M x u → Q x e → ∃ a V, pmv_turn Q V x a ∧ Aligned Q e a ∧
      (sx_quiet Q f u → ∀ y v, M y v → Q y e → sx_quiet Q f v →
        ∃ b, pmv_turn Q V y b ∧ Aligned Q e b)

theorem ent_base_iff : ent_base Q e o M ↔ pmx_base Q e o M := by
  constructor
  · rintro ⟨sym,s,f,D,q,d,k,t⟩
    exact ⟨sym,s,f,D,q,d,(ent_local sym s q d).mp k,t⟩
  rintro ⟨sym,s,f,D,q,d,k,t⟩
  exact ⟨sym,s,f,D,q,d,(ent_local sym s q d).mpr k,t⟩

#print axioms ent_keep
#print axioms ent_axis
#print axioms ent_local
#print axioms ent_base
#print axioms ent_base_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
