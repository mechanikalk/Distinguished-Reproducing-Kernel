import ReturnScalarSelection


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

theorem cx_conjugate (s : Start Q e f o) :
    cx_field Q e f Q e f (Adjoint Q e f) := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  refine ⟨⟨fun g => ⟨g.radial,g.1⟩,fun _ r => adjoint_exists p r,?_,?_,?_⟩,?_⟩
  · intro y ry
    obtain ⟨x,h⟩ := adjoint_exists p ry
    exact ⟨x,h.reverse p⟩
  · have add {x y z a b c : X} (u : Adjoint Q e f x a) (v : Adjoint Q e f y b)
        (w : Adjoint Q e f z c) (k : Plus Q e f x y z) : Plus Q e f a b c := by
      obtain ⟨_,r⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin u.1 v.1
      exact adjoint_unique p (u.add p v k r) w ▸ r
    intro _ _ _ _ _ _ u v w
    exact ⟨add u v w,add (u.reverse p) (v.reverse p) (w.reverse p)⟩
  · have mul {x y z a b c : X} (u : Adjoint Q e f x a) (v : Adjoint Q e f y b)
        (w : Adjoint Q e f z c) (k : Times Q e f x y z) : Times Q e f a b c := by
      obtain ⟨_,r⟩ := p.product u.1 v.1
      exact adjoint_unique p (u.product p v k (ab r)) w ▸ r
    intro _ _ _ _ _ _ u v w
    exact ⟨mul u v w,mul (u.reverse p) (v.reverse p) (w.reverse p)⟩
  intro x y a b u v
  constructor
  · intro h
    have eq := adjoint_unique p h u
    subst a
    exact v
  intro h
  have eq := adjoint_unique p (h.reverse p) (v.reverse p)
  subst a
  exact u

/-- The two choices of a skew unit are exchanged by a single
    involution on rows. The same relation carries both signed kernels. -/
theorem cx_symmetry (h : rf_solution Q e K L) (s : Start Q e f o)
    (ph : AxialPhase Q e f o i) :
    ∃ j G, i≠j ∧ Plus Q e f i j o ∧ Bridge Q Q G ∧ G e e ∧ G i j ∧
      (∀ x y, G x y → G y x) ∧ (∀ x y z, G x y → G y z → SameRow Q x z) ∧
      (∀ x y, Radial Q e x → (G x y ↔ Adjoint Q e f x y)) ∧
      ir_carry G K K ∧ ir_carry G L L := by
  have p := s.1.spine
  obtain ⟨j,adj,unit,neg⟩ := ph
  let G := fun x y => ∃ a b c d, Grid Q e f a b x ∧ Grid Q e f c d y ∧
      Adjoint Q e f a c ∧ Adjoint Q e f b d
  have flip : ∀ x y, G x y → G y x := by
    rintro _ _ ⟨a,b,c,d,g,l,u,v⟩
    exact ⟨c,d,a,b,l,g,u.reverse p,v.reverse p⟩
  have send (x : X) : ∃ y, G x y := by
    obtain ⟨a,b,g⟩ := p.cover x
    obtain ⟨c,u⟩ := adjoint_exists p g.1
    obtain ⟨d,v⟩ := adjoint_exists p g.2.1
    obtain ⟨y,l⟩ := p.incidence.make p.moves u.1 v.1
    exact ⟨y,a,b,c,d,g,l,u,v⟩
  have d : Bridge Q Q G := by
    refine ⟨send,fun y => (send y).imp (fun _ => flip _ _),?_⟩
    rintro _ _ _ _ ⟨_,_,_,_,g,g',a,b⟩ ⟨_,_,_,_,l,l',c,d⟩
    exact cx_grid_edge s s (cx_conjugate s) (adjoint_unit p) (adjoint_zero p) g l g' l' a b c d
  have axis {x y} (k : Adjoint Q e f x y) : G x y :=
    ⟨x,o,y,o,p.incidence.axis p.origin k.radial,p.incidence.axis p.origin k.1,k,adjoint_zero p⟩
  have ee := axis (adjoint_unit p)
  have pair := tn_transport h h d
  refine ⟨j,G,phase_distinct p s.from_contact adj unit neg,neg,d,ee,axis adj,flip,
    fun _ _ _ a b => d.same_row (flip _ _ a) b,?_,pair.1.mpr ee,pair.2.mpr ee⟩
  intro x y rx
  refine ⟨?_,axis⟩
  intro xy
  obtain ⟨v,xv⟩ := adjoint_exists p rx
  have eq : y=v := s.1.axis xv.1 (d.same_row xy (axis xv))
  exact eq.symm ▸ xv

#print axioms cx_conjugate
#print axioms cx_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
