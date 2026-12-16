import ReturnSubplaneZero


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

/-- Extend an axial comparison to every point in the source plane. -/
theorem gp_grid_total (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (x : X) :
    ∃ y, gp_grid Q e f R E F T x y := by
  obtain ⟨a,b,g⟩ := s.1.spine.cover x
  obtain ⟨c,ac⟩ := gp_total m g.1
  obtain ⟨d,bd⟩ := gp_total m g.2.1
  have q := t.1.spine
  obtain ⟨y,h⟩ := q.incidence.make q.moves (gp_right m ac) (gp_right m bd)
  exact ⟨y,a,b,c,d,g,h,ac,bd⟩

theorem gp_grid_axis (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (i : T x x') :
    gp_grid Q e f R E F T x x' := by
  have p := s.1.spine
  have q := t.1.spine
  exact ⟨x,o,x',O,p.incidence.axis p.origin (gp_left m i),
    q.incidence.axis q.origin (gp_right m i),i,gp_zero s t m⟩

/-- A point on the source axis has second coordinate zero, which
    forces its image to coincide with its first coordinate. -/
theorem gp_grid_left (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (r : Radial Q e x) : T x x' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨a,b,c,d,u,v,i,j⟩ := g
  obtain ⟨a₀,b₀⟩ := p.incidence.coords p.moves u (p.incidence.axis p.origin r) (fun _ => Iff.rfl)
  subst a b
  have d₀ := gp_single m j (gp_zero s t m)
  subst d
  have eq := t.1.axis v.1 (q.labels v (q.incidence.axis q.origin v.1))
  exact eq.symm ▸ i

/-- Reflection uses injectivity of the axial comparison. No point
    outside the image needs to be assigned a preimage. -/
theorem gp_grid_right (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (r : Radial R E x') : T x x' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨a,b,c,d,u,v,i,j⟩ := g
  obtain ⟨c₀,d₀⟩ := q.incidence.coords q.moves v (q.incidence.axis q.origin r) (fun _ => Iff.rfl)
  subst c d
  have b₀ := gp_inj m j (gp_zero s t m)
  subst b
  have eq := s.1.axis u.1 (p.labels u (p.incidence.axis p.origin u.1))
  exact eq.symm ▸ i

/-- Evaluate the two Hermitian products in source coordinates. Every
    intermediate scalar lies on the interpreted axis, giving the
    corresponding sum of products in the target. -/
theorem gp_grid_values (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (j : gp_grid Q e f R E F T y y') :
    ∃ z z', T z z' ∧ Projective.pairing Q e x y z ∧ Projective.pairing R E x' y' z' := by
  obtain ⟨a,b,a',b',u,u',ta,tb⟩ := g
  obtain ⟨c,d,c',d',v,v',tc,td⟩ := j
  have p := s.1.spine
  obtain ⟨i,ci⟩ := adjoint_exists p v.1
  obtain ⟨h,dh⟩ := adjoint_exists p v.2.1
  obtain ⟨k,ak⟩ := p.product u.1 ci.1
  obtain ⟨l,bl⟩ := p.product u.2.1 dh.1
  obtain ⟨z,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis ak) (product_axis bl)
  obtain ⟨_,ti⟩ := gp_total m ci.1
  obtain ⟨_,th⟩ := gp_total m dh.1
  obtain ⟨_,tk⟩ := gp_total m (product_axis ak)
  obtain ⟨_,tl⟩ := gp_total m (product_axis bl)
  obtain ⟨_,tz⟩ := gp_total m sum.1
  exact ⟨_,_,tz,pair_grid p u v ci dh ak bl sum,
    pair_grid t.1.spine u' v' ((gp_star m tc ti).mp ci) ((gp_star m td th).mp dh)
      ((gp_mul m ta ti tk).mp ak) ((gp_mul m tb th tl).mp bl) ((gp_add m tk tl tz).mp sum)⟩

theorem gp_grid_pair (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (j : gp_grid Q e f R E F T y y') (l : T z z') :
    Projective.pairing Q e x y z ↔ Projective.pairing R E x' y' z' := by
  obtain ⟨a,b,i,u,v⟩ := gp_grid_values s t m g j
  constructor
  · intro h
    have e := pair_unique s.1.spine u h
    subst a
    exact gp_single m i l ▸ v
  intro h
  have e := pair_unique t.1.spine v h
  subst b
  exact gp_inj m i l ▸ u

theorem gp_grid_contact (s : Start Q e f o) (l : Radial Q e z) :
    Q e z ↔ Plus Q e f e z o := by
  have p := s.1.spine
  apply (anchor_edge p.incidence p.moves s.from_contact l).trans
  constructor
  · rintro ⟨w,zero,op⟩
    exact p.pin zero ▸ op
  exact fun op => ⟨o,p.origin,op⟩

theorem gp_grid_edge (s : Start Q e f o) (t : Start R E F O)
    (m : gp_axis Q e f R E F T) (g : gp_grid Q e f R E F T x x')
    (j : gp_grid Q e f R E F T y y') : Q x y ↔ R x' y' := by
  obtain ⟨_,_,l,u,v⟩ := gp_grid_values s t m g j
  have a := (pair_hit s.1.spine u).trans (gp_grid_contact s u.1)
  have b := (pair_hit t.1.spine v).trans (gp_grid_contact t v.1)
  exact a.trans ((gp_add m (gp_one m) l (gp_zero s t m)).trans b.symm)

#print axioms gp_grid_total
#print axioms gp_grid_axis
#print axioms gp_grid_left
#print axioms gp_grid_right
#print axioms gp_grid_values
#print axioms gp_grid_pair
#print axioms gp_grid_contact
#print axioms gp_grid_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
