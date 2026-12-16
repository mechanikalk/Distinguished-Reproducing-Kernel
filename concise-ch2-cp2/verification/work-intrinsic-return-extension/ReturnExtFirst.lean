import ReturnExtBase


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E O : Y}

/-- A single reading pins every live radial target in the literal
    identity frame. The axis orbit pins the origin. -/
theorem ex_distinct (g : ir_base Q e o) (h : sc_read Q e o (fun M => M)) :
    DistinctAxis Q e := by
  obtain ⟨sym,zero,sh,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne (sc_first Q e) h
  intro x y rx row
  rcases h x rx with eq|⟨M,N,m,frames⟩
  · subst x
    exact ax.pin (fun z => ne ((s.origin _).mpr z))
      ((s.origin _).mp (fun t k => zero _ ((row t).mp k)))
  have atId := frames _ _ (sc_refl Q)
  obtain ⟨v,ev⟩ := m.1.1 e
  have xv : x=v := (atId v).mpr ⟨e,v,rfl,ev,fun _ => Iff.rfl⟩
  subst v
  exact (show x=y from (atId y).mpr ⟨e,x,rfl,ev,fun t => (row t).symm⟩).symm

/-- Push the first iterate itself across an arbitrary bridge with
    exact axial names at both ends. -/
theorem ex_read_map (p : DistinctAxis Q e) (s : DistinctAxis R E)
    (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (h : sc_read Q e o (fun M => M)) : sc_read R E O (fun M => M) := by
  intro A rA
  obtain ⟨a,da,_,ra⟩ := d.flip.ray de rA
  rcases h a ra with eq|⟨M,N,m,all⟩
  · subst a
    exact .inl (s rA (d.same_row do' da)).symm
  refine .inr ⟨_,_,ir_pair d m,?_⟩
  intro H J g B
  obtain ⟨b,db⟩ := d.right B
  have n := ir_pair d.flip g
  apply (ir_at s d.flip g.1 rA da db).symm.trans
  apply (all _ _ n b).trans
  constructor
  · rintro ⟨t,v,et,tv,row⟩
    obtain ⟨T,dt⟩ := d.left t
    obtain ⟨V,dv⟩ := d.left v
    have ht := (ir_at s d.flip g.1 (.inl rfl) de dt).mp et
    exact ⟨T,V,ht,⟨_,_,dt,dv,tv⟩,(ir_push_row d dv db).mp row⟩
  rintro ⟨T,V,et,tv,row⟩
  obtain ⟨t,dt⟩ := d.right T
  obtain ⟨v,dv⟩ := d.right V
  have ht := (ir_at s d.flip g.1 (.inl rfl) de dt).mpr et
  have rt := ir_axis_move p n.1 (.inl rfl) ht
  exact ⟨t,v,ht,(ir_at p d m.1 rt dt dv).mp tv,(ir_push_row d dv db).mpr row⟩

/-- Induct on the given layer. Its return transfers without a
    specified period or a simultaneous iterate of the motions. -/
theorem ex_return_map (d : Bridge Q R G) (de : G e E) (r : sx_return Q e) :
    sx_return R E := by
  obtain ⟨S,run,hit,align⟩ := r
  have lift : ∃ T, sx_layer R E T ∧ ∀ x y, G x y → (S x ↔ T y) := by
    apply run (fun U => ∃ T, sx_layer R E T ∧ ∀ x y, G x y → (U x ↔ T y))
    · exact ⟨sx_quiet R E,fun _ base _ => base,
        fun _ _ h => ⟨ir_quiet d de h,ir_quiet d.flip de h⟩⟩
    rintro U ⟨T,t,match'⟩
    refine ⟨sx_next R T,fun P base step => step _ (t P base step),?_⟩
    intro x y xy
    exact ⟨ir_next d match' xy,ir_next d.flip (fun a b ba => (match' b a ba).symm) xy⟩
  obtain ⟨T,t,match'⟩ := lift
  refine ⟨T,t,(match' _ _ de).mp hit,?_⟩
  intro y ty
  obtain ⟨x,dx⟩ := d.right y
  exact (ir_aligned d de dx).mp (align x ((match' _ _ dx).mpr ty))

#print axioms ex_distinct
#print axioms ex_read_map
#print axioms ex_return_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
