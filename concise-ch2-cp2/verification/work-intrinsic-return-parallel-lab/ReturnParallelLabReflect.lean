import ReturnParallelLabStage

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

theorem pmx_push (g : Bridge Q Q D) (m : pmx_map Q M) :
    pmx_map Q (ir_push D M) := by
  refine ⟨ir_total g m.1,ir_onto g m.2.1,?_⟩
  rintro t a b c d nt ⟨x,u,xa,uc,p⟩ ⟨y,v,yb,vd,q⟩ h
  obtain ⟨k,kt⟩ := g.right t
  have nk : ¬ Origin Q k := fun z => nt ((g.origin kt).mp z)
  exact (ir_same g kt uc vd).mp (m.2.2 nk p q ((ir_same g kt xa yb).mpr h))

theorem pmx_pair (g : pmx_stage Q e o) (p : sc_pair Q H J) :
    pmx_map Q H ∧ H o o := by
  have s := sx_graph g.1 g.2.1 g.2.2.1
  obtain ⟨a,oa⟩ := p.1.1 o
  exact ⟨pmx_of (parallel_under s.reverse (sc_link g.1 s p).parallel),
    pmx_zero g ((sc_origin p oa).mp g.2.1) ▸ oa⟩

/-- Reach any desired label by a forward displacement. -/
theorem pmx_move (g : pmx_stage Q e o) (m : pmx_map Q M) (oe : M o e)
    (x : X) : ∃ H, pmx_map Q H ∧ H o x := by
  obtain ⟨a,D,d,xa,ea⟩ := g.2.2.2.2.1 x
  rcases pmx_axis g ea with eq|⟨H,J,p,pa⟩
  · subst a
    exact ⟨Eq,(pmx_pair g (sc_refl Q)).1,(pmx_zero g ((d.origin xa).mpr g.2.1)).symm⟩
  obtain ⟨u,ou⟩ := d.left o
  have oo : D o o := pmx_zero g ((d.origin ou).mp g.2.1) ▸ ou
  exact ⟨_,pmx_push d.flip (pmx_join m (pmx_pair g p).1),o,a,oo,xa,e,oe,pa⟩

/-- A changed row cannot share a positive comparison with any
fixed row. No reflection is used here. -/
theorem pmx_spread (g : pmx_stage Q e o) (m : pmx_map Q M) (oo : M o o)
    (xy : M x y) :
    SameRow Q x y ∨ ∀ a b, M a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨z,r,row⟩ := pmx_aligned g m oo xy
  rcases r with eq|miss
  · subst z
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (g.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet g.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing two marks suffices for a forward displacement to fix
every row. -/
theorem pmx_rigid (g : pmx_stage Q e o) (m : pmx_map Q M) (oo : M o o)
    (ee : M e e) (xy : M x y) : SameRow Q x y := by
  rcases pmx_spread g m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases pmx_axis g ex with eq|⟨_,_,p,px⟩
  · subst x
    exact pmx_row g.1 m oo xy (fun _ => Iff.rfl)
  apply False.elim
  apply g.2.2.2.2.2.1
  intro a
  obtain ⟨b,ab⟩ := m.1 a
  rcases pmx_spread g m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

/-- Precompose an arbitrary forward map so that the composite fixes
the empty row and the reference. -/
theorem pmx_normal (g : pmx_stage Q e o) (m : pmx_map Q M) (oe : M o e)
    (p : pmx_map Q P) : ∃ H, pmx_map Q H ∧
      ∀ x y, Chain H P x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := pmx_move g m oe a
  have n := pmx_join t p
  have oo : Chain T P o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (pmx_aligned g n oo be)
  rcases pmx_axis g eb with eq|⟨H,J,h,hb⟩
  · subst b
    have row := pmx_row g.1 n oo be (fun _ => Iff.rfl)
    exact False.elim (g.2.2.1 fun v ev => g.2.1 v ((row v).mpr ev))
  obtain ⟨l,hold⟩ := pmx_pair g h
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨z,⟨u,xu,uz⟩,zy⟩
  exact pmx_rigid g (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,hb,be⟩ ⟨u,xu,z,uz,zy⟩

/-- Every forward displacement in this setting reflects every
live projection. It need not be the displacement of the datum. -/
theorem pmx_reflect (g : pmx_stage Q e o) (m : pmx_map Q M) (oe : M o e)
    (p : pmx_map Q P) : Generation.Parallel Q P := by
  obtain ⟨H,h,fix⟩ := pmx_normal g m oe p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))


#print axioms pmx_push
#print axioms pmx_pair
#print axioms pmx_move
#print axioms pmx_spread
#print axioms pmx_rigid
#print axioms pmx_normal
#print axioms pmx_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
