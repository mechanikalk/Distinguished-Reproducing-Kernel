import SymmetryCoreRecover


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

theorem sc_first (Q : X → X → Prop) (e : X) :
    sc_run Q e (sx_quiet Q e) (fun M => M) := fun _ first _ => first

theorem sc_single {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (run : sc_run Q e S W) (r : sc_read Q e o W) : sc_read Q e o (fun M => M) := by
  intro a ra
  exact (r a ra).imp id fun ⟨_,_,m,c⟩ => ⟨_,_,sc_pair_run run m,c⟩

theorem sc_first_of (st : Start Q e f o) : sc_read Q e o (fun M => M) := by
  have p := (start_iff.mp st).realizes.spine
  have center := (central_iff p).mpr ((commute_abelian p).mp st.2.1)
  intro a ra
  rcases rl_one_hit (sx_of_start st).2 ra with eq|⟨⟨M,N,h,ea⟩,_⟩
  · exact .inl eq
  have m := sc_basic h
  refine .inr ⟨M,N,m,?_⟩
  intro U V g b
  have unique {t v w} (et : U e t) (tv : M t v) (aw : U a w) : v=w :=
    center _ _ (sc_parallel p m) (sc_parallel p g) (sc_fixed p m) (sc_fixed p g)
      a t v w ea et tv aw
  constructor
  · intro ab
    obtain ⟨t,et⟩ := g.1.1 e
    obtain ⟨v,tv⟩ := m.1.1 t
    exact ⟨_,_,et,tv,by rw [unique et tv ab]; exact fun _ => Iff.rfl⟩
  rintro ⟨t,v,et,tv,row⟩
  obtain ⟨w,aw⟩ := g.1.1 a
  have rw' := p.parallel_axis (sc_parallel p g) (sc_fixed p g) ra aw
  have row' : SameRow Q w b := unique et tv aw ▸ row
  exact (p.axis rw' (fun j => (row' j).symm)).symm ▸ aw

theorem sc_first_abelian (p : Spine Q e f o) (r : sc_read Q e o (fun M => M)) :
    Abelian Q e f := by
  intro a b d ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases r a ra with eq|⟨M,N,m,all⟩
  · subst a
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  rcases r b rb with eq|⟨U,V,n,other⟩
  · subst b
    obtain rfl := p.incidence.rays.single ab (p.times_zero_right ra)
    exact p.times_zero_left ra
  obtain ⟨t,et⟩ := m.1.1 e
  obtain ⟨z,ez⟩ := n.1.1 e
  have at' : a=t := (all _ _ (sc_refl Q) t).mpr ⟨e,t,rfl,et,fun _ => Iff.rfl⟩
  have bz : b=z := (other _ _ (sc_refl Q) z).mpr ⟨e,z,rfl,ez,fun _ => Iff.rfl⟩
  subst t
  subst z
  obtain ⟨w,bw⟩ := m.1.1 b
  have aw := (all _ _ n w).mpr ⟨b,w,ez,bw,fun _ => Iff.rfl⟩
  have dw := p.incidence.rays.single ab (sc_product p m et rb bw)
  exact dw.symm ▸ sc_product p n ez ra aw

/-- The two requirements are imposed separately. No relation
    between the length of the two iterations is required. -/
def sc_separate (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∃ S W, sc_run Q e S W ∧ sc_read Q e o W

theorem sc_plain :
    sc_base Q e o ∧ sc_separate Q e o ↔ ∃ i, Start Q e i o := by
  constructor
  · rintro ⟨⟨sym,thin,zero,sh,turn,test⟩,r,S,W,run,read⟩
    have ne := sc_live sym sh
    have s := sx_graph sym zero ne
    have ax := sc_run_axis sym s zero ne run read
    have rot := sc_position s turn
    have step := sc_step sym zero sh rot ax
    obtain ⟨f,nf,ef⟩ := sx_live ne r
    have reach := sc_reach sym zero ne step r s ax (sc_orient s rot) test nf ef
    obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
    have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
    obtain ⟨i,p,unit⟩ := sc_spine sym zero thin s ax rot sl oe ao ae reach
    exact ⟨i,start_iff.mpr ((commute_presents p).mpr
      ⟨unit,(commute_abelian p).mpr (sc_first_abelian p (sc_single run read))⟩)⟩
  rintro ⟨_,st⟩
  exact ⟨sc_base_of st,sx_return_of st,_,_,sc_first Q e,sc_first_of st⟩

#print axioms sc_first
#print axioms sc_single
#print axioms sc_first_of
#print axioms sc_first_abelian
#print axioms sc_separate
#print axioms sc_plain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
