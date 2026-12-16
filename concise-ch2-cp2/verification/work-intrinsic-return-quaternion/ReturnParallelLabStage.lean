import ReturnParallelLabEmpty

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
theorem pmx_turns (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (zero : Origin Q o) (axis : pj_axis Q e o)
    (d : Bridge Q Q D) (fe : D f e)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  have ne : e≠o := fun eq => pmx_live sym step (eq.symm ▸ zero)
  have src (x : X) (xe : Q x e) :
      ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨a,A,r,xa,ea⟩ := loc _ xe
    have away : a≠o := fun eq => (r.origin xa).mpr (eq.symm ▸ zero) e xe
    exact ⟨a,A,r,xa,((axis a (co_radial axis ne ea)).resolve_left away).1⟩
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  intro y
  rcases pmx_detect sym step src axis zero d fe (sc_refl Q) rfl y with yes|fy
  · exact yes
  rcases pmx_detect sym step src axis zero ident (show e=e from rfl) (sc_refl Q) rfl y with yes|ey
  · exact yes
  exact ⟨y,Eq,ident,rfl,y,zero_axis (seen y ey fy),fun _ => Iff.rfl⟩


/-- A chart-free setting for forward displacement. -/
def pmx_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ ¬ Origin Q e ∧ pj_axis Q e o ∧
  (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) ∧
  (¬ ∀ y, Aligned Q e y) ∧
  ∃ f, ¬ Origin Q f ∧ ∀ x, sx_quiet Q f x ↔ Aligned Q e x

theorem pmx_stage_of (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o) (move : ¬ rb_still Q e)
    (proj : ∀ x y u v, M x u → M y v → Q x e → Q y e → sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y)
    (joint : ∀ x y, sx_quiet Q e x → sx_quiet Q f x → sx_quiet Q e y → sx_quiet Q f y → SameRow Q x y) :
    pmx_stage Q e o := by
  have z := pmx_empty sym step loc q joint ax move
  have ne := pmx_live sym step
  have nf : ¬ Origin Q f := fun h => ne ((d.origin fe).mp h)
  have away : e ≠ o := fun eq => ne (eq.symm ▸ z)
  have back := lc_transverse sym ax z q d fe
  have seen (x : X) (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x :=
    fun t xt => z t ((joint x o ex fx (fun k _ => z k) (fun k _ => z k) t).mp xt)
  refine ⟨sym,z,ne,ax,pmx_turns sym step loc z ax d fe seen,ge_off sym nf q,f,nf,?_⟩
  intro x
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨⟨_,_,p,et⟩,_⟩ := (ax t rt).resolve_left
        (fun eq => z x (eq ▸ sym _ _ xt))
      obtain ⟨a,ra,ea⟩ := (step.2.2 _ _ step.2.1).resolve_left (z e)
      obtain ⟨⟨_,_,h,ha⟩,_⟩ := (ax a ra).resolve_left
        (fun eq => z e (eq ▸ sym _ _ ea))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      have fa := oc_quiet sym h ha back
      have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
        have sm := step.1.2.2 nf ij step.2.1
          (fun w rw => ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
        exact fun w rw h => back w rw ((sm w rw).mp h)
      obtain ⟨u,au⟩ := step.1.1 a
      obtain ⟨v,bv⟩ := step.1.1 b
      have ab := proj a b u v au bv (sym _ _ ea) be (silent au fa) (silent bv fb)
      exact (p.2.1.2.2 bx e).mp ⟨a,ra,ab⟩
    exact ⟨x,zero_axis (seen x ex fx),fun _ => Iff.rfl⟩
  intro ex
  rcases ax x (co_radial ax away ex) with eq|⟨⟨_,_,m,ex'⟩,_⟩
  · subst x
    exact fun t _ => z t
  exact oc_quiet sym m ex' back

theorem pmx_zero (g : pmx_stage Q e o) (z : Origin Q x) : x=o :=
  co_only g.2.2.2.1 (fun eq => g.2.2.1 (eq.symm ▸ g.2.1)) g.2.2.2.2.2.1
    (fun _ => ⟨x,zero_axis z,fun _ => Iff.rfl⟩)

theorem pmx_axis (g : pmx_stage Q e o) (a : Aligned Q e x) :
    x=o ∨ ∃ H J, sc_pair Q H J ∧ H e x :=
  (g.2.2.2.1 _ (co_radial g.2.2.2.1
    (fun eq => g.2.2.1 (eq.symm ▸ g.2.1)) a)).imp id And.left

/-- A forward motion fixing the empty row cannot change the
direction of any input. -/
theorem pmx_aligned (g : pmx_stage Q e o) (m : pmx_map Q M)
    (oo : M o o) (xy : M x y) : Aligned Q x y := by
  obtain ⟨f,nf,line⟩ := g.2.2.2.2.2.2
  obtain ⟨a,D,d,xa,ea⟩ := g.2.2.2.2.1 x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun z => nf ((d.origin kf).mp z)
  have kx := rr_quiet d.flip kf xa ((line _).mpr ea)
  have z := g.2.1
  have ky : sx_quiet Q k y := by
    have se := m.2.2 nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (line _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases pmx_axis g ea with eq|⟨_,_,p,pa⟩
  · subst a
    exact total_aligned_flip ⟨o,zero_axis z,fun _ => Iff.rfl⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))


#print axioms pmx_turns
#print axioms pmx_stage
#print axioms pmx_stage_of
#print axioms pmx_zero
#print axioms pmx_axis
#print axioms pmx_aligned
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
