import PolarInput
import PolarSolve
import PolarExpansion
import PolarScaling

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput

/-- The same scalar can be read either at two opposite inputs or
    from the two faces at one input, reversing the reciprocal. -/
theorem pz_two (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L)
    (ac : Aligned Q e c) :
    ∃ x n a b z, Aligned Q e x ∧ IntrinsicSum Q x n o ∧
      K x e a ∧ K n e b ∧ L x e z ∧ ac_recip Q e o z b ∧ IntrinsicSum Q a b c := by
  obtain ⟨d,t,s,v,y,x,n,ee,de,tt,dv,sy,xx,rx,rn,xn⟩ := pz_solve w ac
  obtain ⟨a,pa,_⟩ := ac_shift_total w rx
  obtain ⟨b,pb,rb⟩ := ac_shift_total w rn
  obtain ⟨z,bz⟩ := ac_recip_total w rb
  have l := ((tl_formula w).mp read).2
  refine ⟨x,n,a,b,z,rx,xn,(pz_at w read rx).mpr pa,(pz_at w read rn).mpr pb,
    (l x e z).mpr ⟨x,n,b,ap_scalar w rx,xn,pb,bz⟩,?_,pz_polar w rx xn pa pb xx ee de tt sy dv⟩
  rcases bz with ⟨bo,zo⟩|m
  · exact .inl ⟨zo,bo⟩
  exact .inr (am_reverse w m)

/-- Two readings in one unit column characterize the scalar line
    using the contact relation alone for addition and opposition. -/
theorem pz_totals (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L) :
    oppositeTotal Q e K c ↔ complexRow Q e c := by
  constructor
  · rintro ⟨x,n,_,a,b,_,_,_,xa,nb,ab⟩
    have h := pz_cube_axis w ((pz_column w read).mp ⟨x,xa⟩)
    have k := pz_cube_axis w ((pz_column w read).mp ⟨n,nb⟩)
    exact rw_line.mpr (an_sum_axis w h k ((tl_add w).mp ab))
  intro hc
  obtain ⟨x,n,a,b,_,rx,xn,xa,nb,_,_,ab⟩ := pz_two w read (rw_line.mp hc)
  exact ⟨x,n,o,a,b,rw_line.mpr rx,ra_origin w,(tl_add w).mpr xn,xa,nb,(tl_add w).mpr ab⟩

theorem pz_single (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L) :
    singleReturn Q e K ↔ ∀ a, complexRow Q e a → pz_cube Q e o a :=
  ⟨fun p a ha => (pz_column w read).mp (p a ((pz_totals w read).mpr ha)),
   fun p a ha => (pz_column w read).mpr (p a ((pz_totals w read).mp ha))⟩

/-- Output stability concerns the set of available answers at a fixed mark.
    It makes no change to the preservation law on pairs of inputs. -/
theorem pz_stable (w : rw_marked Q e o f M D P) (read : Concise.ContactInput.readings Q e K L) :
    stableColumn Q e K ↔ singleReturn Q e K := by
  apply Iff.trans _ (pz_single w read).symm
  constructor
  · intro stable a ha
    rcases ra_axis w (rw_line.mp ha) with ao|⟨H,J,m,ea⟩
    · exact ⟨o,o,am_zero_left,.inl ⟨am_refl,ao⟩⟩
    obtain ⟨x,xe⟩ := (pz_column w read).mpr pz_cube_one
    have p := pmv_of m
    exact (pz_column w read).mp (stable H J (rw_pair_literal.mpr p.1)
      (rw_pair_literal.mpr p.2.1) p.2.2 x e a xe ea)
  intro all _ _ motion _ _ x a b xa ab
  have ra := pz_cube_axis w ((pz_column w read).mp ⟨x,xa⟩)
  exact (pz_column w read).mpr (all b ((motion.2.2 ab e).mp (rw_line.mpr ra)))

theorem pz_from_rows (h : rows Q) :
    ∃ e K L, Concise.ContactInput.readings Q e K L ∧
      (∀ c, oppositeTotal Q e K c ↔ complexRow Q e c) ∧
      (stableColumn Q e K ↔ singleReturn Q e K) ∧
      (∀ c, (∃ x, K x e c) ↔ ∃ x, L x e c) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := rw_literal.mp h
  have r := tl_pair w
  exact ⟨_,_,_,r,fun _ => pz_totals w r,pz_stable w r,
    fun _ => (pz_column w r).trans (pz_partner_column w r).symm⟩

#print axioms pz_two
#print axioms pz_totals
#print axioms pz_single
#print axioms pz_stable
#print axioms pz_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
