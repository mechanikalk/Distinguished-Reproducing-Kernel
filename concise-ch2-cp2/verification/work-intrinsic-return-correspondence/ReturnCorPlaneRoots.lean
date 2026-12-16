import ReturnInducedLeast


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

theorem cor_cp_div (s : Start Q e f o) (ca : cb_constructible Q e f o a)
    (cc : cb_constructible Q e f o c) (na : ¬ Origin Q a) (ab : Times Q e f a b c) :
    cb_constructible Q e f o b := by
  have p := s.1.spine
  obtain ⟨_,_,_,ai,ia,_⟩ := p.two_sided_inverse (product_axes ab).1 na
  exact cb_mul (cb_inv ca ai) cc (p.inverse_undo ia ab)

theorem cor_cp_half (s : Start Q e f o) (cy : cb_constructible Q e f o y)
    (xx : Plus Q e f x x y) : cb_constructible Q e f o x := by
  have p := s.1.spine
  have m := Seed.moves p.incidence p.moves
  obtain ⟨d,ee⟩ := m.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have nd : ¬ Origin Q d := by
    intro h
    have eq := (positive_cancel p (unit_square p) (unit_square p) (p.pin h ▸ ee)).1
    exact p.unit (eq.symm ▸ p.origin)
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr xx).1
  obtain ⟨_,dx⟩ := p.product ee.1 rx
  have eq := m.single p.origin (p.right_dist ee (p.unit_left rx) (p.unit_left rx) dx) xx
  exact cor_cp_div s (cb_add cb_one cb_one ee) cy nd (eq ▸ dx)

theorem cor_cp_norm (ca : cb_constructible Q e f o a)
    (cb : cb_constructible Q e f o b) (nrm : CartesianNorm Q e f a b n) :
    cb_constructible Q e f o n := by
  obtain ⟨_,_,aa,bb,k⟩ := nrm
  exact cb_add (cb_mul ca ca aa) (cb_mul cb cb bb) k

theorem cor_cp_inv (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (cx : gp_complex Q e f o i x) (xy : Times Q e f x y e) : gp_complex Q e f o i y := by
  have p := s.1.spine
  obtain ⟨a,b,h,ca,cb⟩ := cx
  obtain ⟨n,_,nrm,_⟩ := h.norm_value p
  obtain ⟨ne,u,v,g,nu,_,nv,_,hz,neg⟩ := (h.inverse_iff p (unit_central (cx_ab s)) ph nrm).mp xy
  have nn : ¬ Origin Q n := fun h => ne (p.pin h)
  have cn := cor_cp_norm ca cb nrm
  exact ⟨u,v,g,cor_cp_div s cn ca nn nu,cor_cp_div s cn (cb_neg cb (p.pin hz ▸ neg)) nn nv⟩

/-- For x = a + ib, the norm of x is the nonnegative root of the norm
    of x². Adding the real part of x² gives twice a², leaving b² by
    subtraction. This computes both squares even when one part vanishes. -/
theorem cor_cp_root (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (cy : gp_complex Q e f o i y) (xx : Times Q e f x x y) : gp_complex Q e f o i x := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  obtain ⟨u,v,l,cu,cv⟩ := cy
  obtain ⟨a,b,g⟩ := cartesian_exists p ab ph (product_axes xx).1
  obtain ⟨_,_,_,_,aa,bb,_,_,real,_⟩ := (cx_mul p ab ph g g l).mp xx
  obtain ⟨n,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis aa) (product_axis bb)
  obtain ⟨j,xj,xj'⟩ := g.norm p ab ph ⟨_,_,aa,bb,sum⟩
  obtain ⟨w,_,nrm,_⟩ := l.norm_value p
  obtain ⟨k,yk,yk'⟩ := l.norm p ab ph nrm
  obtain ⟨_,jj⟩ := p.product xj.1 xj.1
  have eq := adjoint_unique p (xj.product p xj xx jj) yk
  have nn := product_rectangle p ab xj' xj' xx (eq ▸ jj) yk'
  have cn := cb_root (cor_cp_norm cu cv nrm) ⟨x,j,xj,xj'⟩ nn
  obtain ⟨_,plus⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin sum.1 l.realPart.1
  have caa := cor_cp_half s (cb_add cn cu plus) (add_chain p sum real plus)
  have cbb := ge_match_gap s caa cn sum
  exact ⟨a,b,g,cb_real_root h s caa g.realPart aa,cb_real_root h s cbb g.imagPart bb⟩

#print axioms cor_cp_div
#print axioms cor_cp_half
#print axioms cor_cp_norm
#print axioms cor_cp_inv
#print axioms cor_cp_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

