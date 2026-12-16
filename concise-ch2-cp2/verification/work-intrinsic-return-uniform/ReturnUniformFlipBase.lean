import ReturnUniformNegative
import ReturnUniformDoubleGrowth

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

/-- Transport the weaker geometric tests to negated columns after
    moving the reference to a different scale. The contact supplying a
    crossed test is independent of the old loop. -/
theorem uf_flip_base (h : ex_joint Q e o M) (p : ge_direct_map Q J)
    (j : sc_pair Q J J) (sep : ∀ {a b}, SameRow Q a b → a=b)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a) :
    gr_base (ge_direct_twist Q J) a o (Chain J (Chain (Reverse V) (Chain M U))) := by
  let R := ge_direct_twist Q J
  let T := Chain (Reverse V) (Chain M U)
  obtain ⟨base,_⟩ := uf_negative h p j sep loop
  have sym : ∀ x y, R x y → R y x := base.1
  have shift := gr_dilate_shift h d ea
  obtain ⟨neq,loc,turn⟩ := gr_dilate_change h d ea
  have live := ex_live_e h.1 shift
  have zero := (ex_projections h).1
  have z := (ge_direct_org p).mpr zero
  have l : ¬ Origin R a := fun bad => live ((ge_direct_org p).mp bad)
  obtain ⟨u,au⟩ := (((ex_projections h).2.1 a).2).resolve_left neq
  obtain ⟨t,ut⟩ := p.1 u
  have hit : R a t := ⟨u,p.2.1 ut,au⟩
  have local' := ge_direct_local p sep (ge_local h.1 live neq loc)
  have axis := ge_preaxis hit local' (ge_prior sym z l local')
  have zs := sx_graph h.1 zero (ex_live_e h.1 (ex_shift_of h.2.1))
  have pj := parallel_under zs.reverse (sc_link h.1 zs j).parallel
  have f := chain_parallel pj shift.1
  have step : ex_shift R a o (Chain J T) := by
    refine ⟨⟨f.total,f.onto,?_⟩,⟨_,gr_dilate_zero h j,shift.2.1⟩,?_⟩
    · intro k _ _ _ _ nk xu yv
      exact (ge_direct_same p).trans ((f.compare (fun z => nk ((ge_direct_org p).mpr z)) xu yv).trans (ge_direct_same p).symm)
    rintro x y ⟨u,xu,uy⟩
    rcases shift.2.2 u y uy with ue|⟨v,rv,yv⟩
    · obtain ⟨b,ab⟩ := p.1 a
      exact .inl ⟨b,ab,(j.2.2 (p.2.1 xu) ab).mp ue⟩
    obtain ⟨b,vb⟩ := p.1 v
    exact .inr ⟨b,(ge_direct_ray p).mpr ((p.2.2.2 vb a).mp rv),v,p.2.1 vb,yv⟩
  have turns (x : X) : ∃ y D, Bridge R R D ∧ D x y ∧ Aligned R a y ∧ ge_cross R a D D := by
    obtain ⟨y,D,r,xy,al⟩ := ge_turns h.1 live neq loc turn x
    have d' := ge_direct_turn p sep r (by
      intro a b u v ab au bv
      obtain ⟨i,k,ai,bk,ik⟩ := r.2.2.2 _ _ j a b ab
      exact p.2.2.1 ai au ▸ p.2.2.1 bk bv ▸ ik)
    exact ⟨y,D,⟨d'.1,d'.2.1,d'.2.2.1⟩,xy,(ge_direct_ali p).mpr al,ge_diag hit d'⟩
  obtain ⟨f,nf,af⟩ := ge_quiet l neq axis
  obtain ⟨y,D,r,fy,al,k⟩ := turns f
  refine ⟨sym,step,axis,?_,f,y,D,nf,af,r,fy,al,k⟩
  intro x
  obtain ⟨z,A,b,xz,v,_⟩ := turns x
  exact ⟨z,A,b,xz,v⟩

#print axioms uf_flip_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
