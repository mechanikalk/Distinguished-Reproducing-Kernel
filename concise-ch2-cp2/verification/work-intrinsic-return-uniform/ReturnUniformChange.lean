import ReturnUniformSquare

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

/-- A paired change of reference preserves the actual axial names. -/
theorem uf_ray (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) (b : X) :
    Radial Q a b ↔ Radial Q e b := by
  have rb : Aligned Q a b ↔ Aligned Q e b :=
    ⟨fun h => total_aligned_flip ((d.1.2.2 ea b).mpr (total_aligned_flip h)),
     fun h => total_aligned_flip ((d.1.2.2 ea b).mp (total_aligned_flip h))⟩
  have live := ex_live_e h.1 h.2.1
  have ne : e≠o := fun eq => live ((uf_classify h e).1.mpr eq)
  refine ⟨fun r => ge_aligned live ne h.2.2.1 (rb.mp ⟨_,r,fun _ => Iff.rfl⟩),?_⟩
  intro r
  obtain ⟨t,rt,row⟩ := rb.mpr ⟨_,r,fun _ => Iff.rfl⟩
  exact uf_pin h r row ▸ rt

/-- Follow the second track of the same walk. Change the starting
    layer pointwise, avoiding equality between predicates. -/
theorem uf_change_track {S : X → Prop}
    (ray : ∀ t, Radial Q a t ↔ Radial Q e t) (w : rb_walk Q e a N S x b) :
    ∃ T, ge_walk Q a N T b ∧ ∀ y, T y ↔ S y := by
  apply w (fun A _ y => ∃ T, ge_walk Q a N T y ∧ ∀ z, T z ↔ A z)
  · intro u v _ av
    exact ⟨_,fun _ start _ => start _ av,fun _ =>
      ⟨fun h t rt => h t ((ray t).mpr rt),fun h t rt => h t ((ray t).mp rt)⟩⟩
  rintro A i j u v ⟨T,p,eq⟩ _ jv
  exact ⟨sx_next Q T,fun P start step => step T _ _ (p P start step) jv,
    fun _ => exists_congr fun t => and_congr Iff.rfl (and_congr (eq t) Iff.rfl)⟩

/-- The base walk to a preimage of the desired target simultaneously
    returns at that target when followed from the changed reference. -/
theorem uf_change_walk (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a)
    (rb : Radial Q a b) :
    b=o ∨ ∃ H J S, sc_pair Q H J ∧ ge_walk Q a H S b ∧ S b ∧ ∀ y, S y → Radial Q b y := by
  have live := ex_live_e h.1 h.2.1
  have ne : e≠o := fun eq => live ((uf_classify h e).1.mpr eq)
  have ray := uf_ray h d ea
  have r := (ray b).mp rb
  rcases ct_partner (gr_local h) r with eq|⟨P,R,q,eb⟩
  · exact .inl eq
  obtain ⟨x,xb⟩ := d.1.2.1 b
  have rx := ge_aligned live ne h.2.2.1 ((d.1.2.2 xb e).mpr ⟨_,r,fun _ => Iff.rfl⟩)
  rcases h.2.2.1 x rx with eq|⟨H,J,S,m,c,w,sx,ret⟩
  · subst x
    exact .inl ((uf_classify h b).1.mp ((sc_origin d xb).mp (gr_origin h).1))
  obtain ⟨z,v,walk,xv,vz⟩ := ge_joint h.1 live ne h.2.2.1 m c d ea w
  have zb : z=b := uf_pin h r (fun t => (vz t).symm.trans (sc_row d xv xb t))
  subst z
  obtain ⟨T,p,eq⟩ := uf_change_track ray walk
  obtain ⟨_,run,_,_⟩ := rb_trace walk
  refine .inr ⟨H,J,T,m,p,(eq b).mpr (ex_layer h.1 (sc_layer run) d xb sx),?_⟩
  intro y ty
  have xy : Aligned Q x y := ⟨_,ret y ((eq y).mp ty),fun _ => Iff.rfl⟩
  have by' := total_aligned_flip ((d.1.2.2 xb y).mp (total_aligned_flip xy))
  have ey := total_aligned_flip ((q.1.2.2 eb y).mpr (total_aligned_flip by'))
  exact (uf_ray h q eb y).mpr (ge_aligned live ne h.2.2.1 ey)

/-- The new mark has all ordinary alignments and one crossed
    transverse turn. No recourse to a growing displacement is needed. -/
theorem uf_change (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    a≠o ∧ ge_axis Q a o ∧
    (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y) ∧
    (∃ f y D, ¬ Origin Q f ∧ sx_quiet Q a f ∧ Bridge Q Q D ∧ D f y ∧
      Aligned Q a y ∧ ge_cross Q a D D) := by
  have live := ex_live_e h.1 h.2.1
  have neq : e≠o := fun eq => live ((uf_classify h e).1.mpr eq)
  have ne : a≠o := fun eq => live ((sc_origin d ea).mpr ((uf_classify h a).1.mpr eq))
  obtain ⟨t,at'⟩ := (uf_classify h a).2.resolve_left ne
  have re {y : X} (ey : Aligned Q e y) : Aligned Q a y :=
    total_aligned_flip ((d.1.2.2 ea y).mp (total_aligned_flip ey))
  refine ⟨ne,?_,?_,?_⟩
  · intro b rb
    rcases uf_change_walk h d ea rb with eq|⟨H,J,S,m,w⟩
    · exact .inl eq
    refine .inr ⟨H,J,S,m,ge_pair_cross at' ?_ m,w⟩
    intro A B C D i l x y u v ai al lx iy
    obtain ⟨j,_,ej⟩ := uf_positive h
    have cross := ge_pair_cross ej (ge_prior h.1 (gr_origin h).1 live (uf_local h)) u
    exact ge_commute h.1 live neq h.2.2.1 u cross v
      (show Chain C A a x from ⟨l,al,lx⟩) ⟨i,ai,iy⟩
  · intro x
    obtain ⟨y,D,p,xy,ey⟩ := h.2.2.2.1 x
    exact ⟨y,D,p,xy,re ey⟩
  obtain ⟨f,y,D,nf,ef,p,fy,ey,c⟩ := h.2.2.2.2
  obtain ⟨T,k,inc⟩ := rb_saturate h.1 (ge_turn h.1 live neq h.2.2.1 p c)
  exact ⟨f,y,T,nf,fun t r => ef t ((uf_ray h d ea t).mp r),
    ⟨k.1,k.2.1,k.2.2.1⟩,inc f y fy,re ey,ge_diag at' k⟩

/-- Applying the two components at opposite ends of the displacement
    preserves every base test, including its contact alternative. -/
theorem uf_change_base (h : gr_base Q e o M) (d : sc_pair Q U V) (ea : U e a) :
    gr_base Q a o (Chain (Reverse V) (Chain M U)) := by
  obtain ⟨ne,loc,turn,one⟩ := uf_change h d ea
  have live := ex_live_e h.1 h.2.1
  have neq : e≠o := fun eq => live ((uf_classify h e).1.mpr eq)
  have v := sc_swap h.1 d
  obtain ⟨vp,vo⟩ := uf_pair h v
  refine ⟨h.1,⟨chain_parallel (parallel_reverse vp) (chain_parallel h.2.1.1 (uf_pair h d).1),
    ⟨o,vo,e,h.2.1.2.1,ea⟩,?_⟩,loc,turn,one⟩
  rintro x y ⟨t,tx,u,tu,uy⟩
  change V t x at tx
  rcases h.2.1.2.2 _ _ tu with hit|⟨j,rj,hj⟩
  · exact .inl ((v.2.2 tx ea).mp hit)
  obtain ⟨k,jk⟩ := v.1.1 j
  have rk := ge_aligned live neq h.2.2.1 ((v.1.2.2 jk e).mp ⟨j,rj,fun _ => Iff.rfl⟩)
  exact .inr ⟨_,(uf_ray h d ea k).mpr rk,(d.2.2 uy jk).mp hj⟩

#print axioms uf_ray
#print axioms uf_change_track
#print axioms uf_change_walk
#print axioms uf_change
#print axioms uf_change_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
