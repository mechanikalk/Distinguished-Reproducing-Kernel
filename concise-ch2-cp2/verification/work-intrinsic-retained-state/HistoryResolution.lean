import HistoryStages


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S : X → Prop} {R : X → X → Prop} {n : Nat}

/-- A test, with no minimum imposed on an admissible comparison.
    The same m is used at every stage. Allow every represented temperature
    at or below the ceiling, so even retuning cannot evade the bound. -/
def Visible (K : X → X → X → Prop) (e f m x : X) :=
  ∃ (i j : Nat) (w u : X), 1 ≤ j ∧ j ≤ i ∧ Temperature.Response K e f x i j w ∧
    Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u

theorem later_small (law : ReturnsAt K e f o) (num : Numeral (Links K) e f n m)
    {l : Nat} (sx : Growth.Stage K l x) (new : ¬ Growth.Stage K n x)
    (hj : 1 ≤ j) (ji : j ≤ i) (resp : Temperature.Response K e f x i j w) :
    ∃ u, Times (Links K) e f m w u ∧ NormLess (Links K) e u e := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨_,_,top⟩ := stage_max law l
  obtain ⟨z,dz,_,xz,_⟩ := Growth.bound p anc ab (top x sx).1
  obtain ⟨d,h,row,sw,wd,he⟩ := budget law hj ji resp
  have zd := datum_functional law.datum _ _ _ _ ((ag _ _ _).mpr dz) row
  subst z
  have lt := norm_strict_left p anc (past law num sx new) ((norm_test p anc _ _).mp xz.1)
  exact small p anc ab lt sw (responsive law hj resp) wd he

theorem visible_old (law : ReturnsAt K e f o) (num : Numeral (Links K) e f n m)
    (sx : Growth.Stage K j x) (seen : Visible K e f m x) : Growth.Stage K n x := by
  obtain ⟨p,anc,_⟩ := geometry law
  obtain ⟨_,_,top⟩ := stage_max law j
  rcases stage_test law n (top x sx).1.radial with old|new
  · exact old
  obtain ⟨i,b,w,u,hb,bi,resp,mw,eu⟩ := seen
  obtain ⟨v,mv,lt⟩ := later_small law num sx new hb bi resp
  obtain rfl := p.incidence.rays.single mw mv
  exact (lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) eu)).elim

/-- Every fixed resolution eventually sees exactly the same subtable.
    A new comparison may have an old output, so all three labels matter. -/
theorem stationary (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) :
    ∃ n, Numeral (Links K) e f n m ∧ ∀ j, n ≤ j → ∀ L, FullReply K L →
      ∀ x y z, Visible K e f m x → Visible K e f m y → Visible K e f m z →
        (Growth.Seen L (Growth.Stage K j) x y z ↔ Growth.Seen K (Growth.Stage K n) x y z) := by
  obtain ⟨n,num⟩ := numbered (geometry law).1 mk
  refine ⟨n,num,?_⟩
  intro j le L reply x y z vx vy vz
  have ag := MatchesAll.same (datum_full law.datum) reply
  exact ⟨fun h => ⟨visible_old law num h.1 vx,visible_old law num h.2.1 vy,
    visible_old law num h.2.2.1 vz,(ag _ _ _).mpr h.2.2.2⟩,
    fun h => ⟨Growth.later le h.1,Growth.later le h.2.1,Growth.later le h.2.2.1,
      (ag _ _ _).mp h.2.2.2⟩⟩

/-- Conversely one recovered mark suffices for the entire finite state,
    already at the single admissible reading T = 1/4. -/
theorem resolves (law : ReturnsAt K e f o) (n : Nat) :
    ∃ m, Mark (Links K) e m ∧ ∀ x, Growth.Stage K n x →
      ∃ w u, Weight K e f x 2 w ∧ Times (Links K) e f m w u ∧ NormBelow (Links K) e f e u := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨a,sa,top⟩ := stage_max law n
  obtain ⟨b,_,mb,_,bd⟩ := Growth.bound p anc ab (top a sa).1
  obtain ⟨m,bb⟩ := p.product mb.radial mb.radial
  have mm := mark_mul p mb mb bb
  refine ⟨m,mm,?_⟩
  intro x sx
  obtain ⟨w,wt,sw,_⟩ := weight law x 2
  obtain ⟨u,mw⟩ := p.product mm.radial (norm_square_fixed p sw).1
  refine ⟨w,u,wt,mw,?_⟩
  obtain ⟨d,v,row,pow,inv⟩ := wt
  obtain ⟨mx,xa⟩ := top x sx
  obtain ⟨md,db⟩ := bd x x d mx mx xa xa ((ag _ _ _).mp row)
  obtain ⟨q,⟨_,⟨_,rfl⟩,ed⟩,qd⟩ := pow
  obtain rfl := p.incidence.rays.single ed (p.unit_left md.radial)
  exact norm_mul p (unit_central ab) sw (ab inv) (ab mw) (Growth.products p anc ab md mb db db qd bb)

theorem recover_stage (law : ReturnsAt K e f o) (n : Nat) :
    ∃ m, Mark (Links K) e m ∧ ∀ x, Growth.Stage K n x → Visible K e f m x := by
  obtain ⟨m,mm,get⟩ := resolves law n
  refine ⟨m,mm,?_⟩
  intro x sx
  obtain ⟨w,u,wt,mw,eu⟩ := get x sx
  exact ⟨2,1,w,u,Nat.le_refl _,Nat.le.step (Nat.le_refl _),(represented law).mpr wt,mw,eu⟩

#print axioms Visible
#print axioms later_small
#print axioms visible_old
#print axioms stationary
#print axioms resolves
#print axioms recover_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
