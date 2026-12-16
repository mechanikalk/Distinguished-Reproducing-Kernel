import ReturnUniformFlipRead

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


variable {U V : X → X → Prop}

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

variable {J : X → X → Prop}

/-- The new position is visible at a single comparison column missed
    by the entire earlier history. The observations follow the actual
    displacement of the twisted relation. -/
theorem uf_flip_fresh (p : Spine Q e f o) (anc : Anchor Q e) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b) :
    let R := ge_direct_twist Q J
    let N := Chain J (Chain (Reverse V) (Chain M U))
    ∀ n, ∃ z t, gr_path N o (n+1) z ∧ gr_past R N o (n+1) z ∧ ¬ gr_past R N o n z ∧
      R z t ∧ ∀ x, gr_past R N o n x → ¬ R x t := by
  intro R N i
  have base := uf_flip_base h s j sep loop d ea
  obtain ⟨z,r⟩ := gr_total_path base o (i+1)
  have fresh : ¬ gr_past R N o i z := by
    rintro ⟨m,u,le,q,row⟩
    have eq := uf_flip_clock p anc h s j sep loop d ea ba ee q r row
    subst m
    exact Nat.not_succ_le_self i le
  have live : z≠o := by
    intro eq
    exact fresh ⟨0,o,Nat.zero_le i,gr_start N o,eq.symm ▸ (show SameRow R o o from fun _ => Iff.rfl)⟩
  obtain ⟨w,zw⟩ := (((ex_projections h).2.1 z).2).resolve_left live
  obtain ⟨t,wt⟩ := s.1 w
  have rad {k : Nat} {x : X} (q : gr_path N o k x) : Radial Q e x := by
    obtain ⟨u,_,_,_,ru,ux,_⟩ := uf_flip_read p h s j sep loop d ea ba ee q
    exact p.parallel_axis (sc_parallel p d) (sc_fixed p d) ru ux
  refine ⟨z,t,r,⟨_,_,Nat.le_refl _,r,fun _ => Iff.rfl⟩,fresh,⟨w,s.2.1 wt,zw⟩,?_⟩
  rintro x ⟨m,u,le,q,row⟩ xt
  have uw := (ge_direct_read s (s.2.1 wt)).mp ((row t).mpr xt)
  have zu := ((p.pencil (rad r) (fun no => no w zw) u).mpr (rad q)).resolve_right
    fun miss => miss ⟨w,zw,uw⟩
  subst u
  exact fresh ⟨_,_,le,q,fun _ => Iff.rfl⟩

/-- A whole incidence assignment, with genuine comparison growth from
    its origin but no admissible unit, constructed on each separated
    realization carrying a sign reversal. -/
theorem uf_flip_trap (st : Start Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) :
    let R := ge_direct_twist Q J
    ∃ a N, gr_base R a o N ∧ R e e ∧
      (∀ n, ∃ z t, gr_path N o (n+1) z ∧ gr_past R N o (n+1) z ∧ ¬ gr_past R N o n z ∧
        R z t ∧ ∀ x, gr_past R N o n x → ¬ R x t) ∧
      (∃ x, Radial R a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow R x y) ∧
      ¬ ∃ u v T, gr_return R u v T := by
  obtain ⟨_,bad⟩ := uf_negative h s j sep loop
  obtain ⟨U,V,a,b,d,ea,ba,ee⟩ := gr_dilate_two st
  have base := uf_flip_base h s j sep loop d ea
  obtain ⟨x,rx,xx⟩ := (gr_freeze base).mp fun ret => bad ⟨_,_,_,ret⟩
  have chart := sx_table st
  exact ⟨_,_,base,loop,uf_flip_fresh chart.spine chart.anchor h s j sep loop d ea ba ee,
    ⟨x,rx,xx,fun _ _ => gr_stuck base xx⟩,bad⟩

open Concise.ClaudeModel Concise.ClaudeModel.Fld Concise.FieldModel

/-- Strict growth at every step from the exceptional point, with each
    observed comparison kept and a newly occupied column,
    does not by itself supply a return anywhere in the relation. -/
theorem uf_flip_closed :
    ∃ (X : Type) (R : X → X → Prop) (a o e : X) (N : X → X → Prop),
      gr_base R a o N ∧ R e e ∧
      (∀ n, ∃ z t, gr_path N o (n+1) z ∧ gr_past R N o (n+1) z ∧ ¬ gr_past R N o n z ∧
        R z t ∧ ∀ x, gr_past R N o n x → ¬ R x t) ∧
      (∃ x, Radial R a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow R x y) ∧
      ¬ ∃ u v T, gr_return R u v T := by
  let C := Euclid.Complex
  let I := (Concise.ClaudeModel.Q : Pt C → Pt C → Prop)
  have st : Start I pe pf po := model_start
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  have joint : positive_joint (Entries (compactPoint (F:=Euclid.Complex))) :=
    ⟨asym,_,_,r.1.1,(positive_ladder_iff r).mpr heat⟩
  have rep : rl_round I pe po :=
    (bn_move_round (ReflectionExamples.model_frame C).2 _ _).mpr
      ((rl_history r).mpr ((script_sign_history_iff r).mpr joint))
  have g := (ir_relax.mp (sc_base_of st)).2
  have c := sc_cycle_of st rep
  obtain ⟨M,h⟩ := ex_marked.mpr ⟨g,c⟩
  have j := ge_direct_motion_sign (F:=C)
  let J := fun x y : Pt C => y=ge_direct_neg x
  have p : ge_direct_map I J :=
    ⟨fun _ => ⟨_,rfl⟩,by rintro x _ rfl; exact (ge_direct_inv x).symm,
      by rintro x _ _ rfl rfl; rfl,by
        rintro x _ rfl k
        exact ⟨ge_direct_rad,fun v => ge_direct_inv x ▸ ge_direct_rad v⟩⟩
  have loop : ge_direct_twist I J pe pe := ⟨_,rfl,(ge_direct_constants (F:=C)).1⟩
  obtain ⟨a,N,all⟩ := uf_flip_trap st h p j row_inj loop
  exact ⟨_,_,a,_,_,N,all⟩

#print axioms uf_flip_fresh
#print axioms uf_flip_trap
#print axioms uf_flip_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
