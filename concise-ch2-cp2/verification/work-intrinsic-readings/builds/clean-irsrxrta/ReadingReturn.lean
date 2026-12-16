import ReadingModulus

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The value a can be witnessed at arbitrarily high precision arbitrarily
   late. There is no point endpoint and no uniqueness in this assertion. -/
def Recurs (Q : X → X → Prop) (e : X) (A : X → X → X → Prop) (U : X → X → Prop) (a : X) :=
  ∀ t, Positive Q e t → ∀ n, Mark Q e n →
    ∃ k x b, Mark Q e k ∧ Later Q e n k ∧ U k x ∧ Reading A x b ∧ Ball Q e b a t

def Samples (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  ∀ n, Mark Q e n → ∃ u, U n u

def Projected (A : X → X → X → Prop) (U : X → X → Prop) (n a : X) :=
  ∃ x, U n x ∧ Reading A x a

theorem sample_read (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (speed : FastGraph Q e U) (smp : Samples Q e U) :
    Samples Q e (Projected A U) := by
  intro n mn
  obtain ⟨x,xn⟩ := smp n mn
  obtain ⟨_,r⟩ := trace_exists h.spine (map_sample_axis m₀ speed mn xn)
  exact ⟨_,x,xn,(reading_iff h g).mpr r⟩

theorem recurs_of_end (m₀ : Mobile Q e f i) (smp : Samples Q e (Projected A U))
    (p : End Q e (Projected A U) a) : Recurs Q e A U a := by
  intro t ht n mn
  have late : Tail Q e (Later Q e n) := ⟨n,mn,fun _ _ h => h⟩
  obtain ⟨k,mk,nk,r⟩ := take_sample m₀ (both_tails m₀ late (at_end p ht))
  obtain ⟨b,x,u,v⟩ := smp k mk
  exact ⟨k,x,b,mk,nk,u,v,r b ⟨_,u,v⟩⟩

theorem recurs_axis (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (p : Recurs Q e A U a) : Radial Q e a := by
  obtain ⟨_,_,b,_,_,_,v,d⟩ := p e (pos_unit m₀) e m₀.panel.mark_unit
  have rb := ((reading_iff h g).mp v).fixed h.spine
  rcases d with eq|⟨_,_,_,_,sub,_⟩
  · exact eq ▸ rb.1
  exact sub.1

theorem recurs_end (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (speed : FastGraph Q e U) (p : Recurs Q e A U a) :
    End Q e (Projected A U) a := by
  intro t ht
  obtain ⟨r,pr,link⟩ := close_chain m₀ (recurs_axis h g m₀ p) ht
  obtain ⟨j,d,mj,rd,inside⟩ := radius_cofinal m₀ pr
  obtain ⟨k,x,b,mk,jk,hit,val,near⟩ := p r pr j mj
  refine ⟨j,mj,?_⟩
  rintro n mn jn y ⟨w,u,v⟩
  exact link near (reading_ball h g m₀ pr val v
    (inside (radius_fast m₀ speed mj rd mk mn jk jn hit u)))

theorem recurrent_iff (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (speed : FastGraph Q e U) (smp : Samples Q e U) :
    Recurs Q e A U a ↔ End Q e (Projected A U) a :=
  ⟨recurs_end h g m₀ speed,recurs_of_end m₀ (sample_read h g m₀ speed smp)⟩

theorem project_end (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (m₀ : Mobile Q e f i) (p : End Q e U x) (v : Reading A x a) :
    End Q e (Projected A U) a := by
  intro t ht
  apply tail_map (at_end p ht)
  rintro _ _ test _ ⟨_,u,b⟩
  exact reading_ball h g m₀ ht b v (test _ u)

#print axioms Recurs
#print axioms Samples
#print axioms Projected
#print axioms sample_read
#print axioms recurs_of_end
#print axioms recurs_axis
#print axioms recurs_end
#print axioms recurrent_iff
#print axioms project_end
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
