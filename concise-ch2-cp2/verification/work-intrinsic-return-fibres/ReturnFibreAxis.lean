import ReturnFibreOptimum
import ReturnFibreCountMany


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

variable {s : X}

/-- Every scalar is either fixed or supplies an asymmetric reading. -/
theorem fr_axis_fixed (r : ReturnsAt K e f o) (rx : Radial (Links K) e x) :
    (∃ u v a b, K u v a ∧ K v u b ∧ a≠b) ∨ Adjoint (Links K) e f x x := by
  obtain ⟨_,ad⟩ := adjoint_exists r.spine rx
  rcases axis_split r.spine rx ad.1 with eq|ne
  · exact .inr (eq.symm ▸ ad)
  exact .inl (positive_sample_move r ad ne)

/-- The common endpoint form at a live radial endpoint determines
    the first coordinate, since multiplication by its adjoint cancels. -/
theorem fr_axis_first (p : Spine Q e f o)
    (rx : Radial Q e x) (nx : ¬ Origin Q x)
    (gy : Grid Q e f a c y) (gz : Grid Q e f b d z)
    (uy : Projective.form Q e true y x u) (uz : Projective.form Q e true z x u) :
    a=b := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨i,xi⟩ := adjoint_exists p rx
  obtain ⟨_,ai⟩ := p.product gy.1 xi.1
  obtain ⟨_,bi⟩ := p.product gz.1 xi.1
  have py := pair_grid p gy (p.row_zero rx) xi (adjoint_zero p) ai
    (p.times_zero_right gy.2.1) (op.plus_zero (product_axis ai) p.origin)
  have pz := pair_grid p gz (p.row_zero rx) xi (adjoint_zero p) bi
    (p.times_zero_right gz.2.1) (op.plus_zero (product_axis bi) p.origin)
  obtain ⟨_,yy,ey⟩ := uy
  obtain ⟨_,zz,ez⟩ := uz
  obtain rfl := pair_unique p yy py
  obtain rfl := pair_unique p zz pz
  have add := p.incidence.projective_plus p.moves
  obtain rfl := op.cancel p.origin ((add _ _ _).mp ey) ((add _ _ _).mp ez)
  exact p.cancel_right (xi.live p nx) ai bi

/-- At a fixed height, one endpoint form confines the point to a pair
    of rows related by reflection of the second coordinate, unless
    a scalar is moved by the involution. -/
theorem fr_axis_two (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (hy : Projective.form (Links K) e true y y b)
    (uy : Projective.form (Links K) e true y x u) :
    ∃ w, ∀ z, Projective.form (Links K) e true z z b →
      Projective.form (Links K) e true z x u →
      (∃ i j a d, K i j a ∧ K j i d ∧ a≠d) ∨
        SameRow (Links K) z y ∨ SameRow (Links K) z w := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨a,c,gy⟩ := p.cover y
  obtain ⟨k,ck⟩ := op.solve p.origin gy.2.1 (zero_axis p.origin)
  obtain ⟨w,gw⟩ := p.incidence.make p.moves gy.1 ((add _ _ _).mpr ck).2.1
  refine ⟨w,?_⟩
  intro z hz uz
  obtain ⟨_,d,gz⟩ := p.cover z
  obtain rfl := fr_axis_first p rx nx gz gy uz uy
  rcases fr_axis_fixed r gy.2.1 with hit|fc
  · exact .inl hit
  rcases fr_axis_fixed r gz.2.1 with hit|fd
  · exact .inl hit
  obtain ⟨_,ad⟩ := adjoint_exists p gy.1
  obtain ⟨_,aa⟩ := p.product gy.1 ad.1
  obtain ⟨_,cc⟩ := p.product gy.2.1 gy.2.1
  obtain ⟨_,dd⟩ := p.product gz.2.1 gz.2.1
  obtain ⟨_,ac⟩ := op.sum_exists p.origin (product_axis aa) (product_axis cc)
  obtain ⟨_,ad'⟩ := op.sum_exists p.origin (product_axis aa) (product_axis dd)
  obtain ⟨_,yy,ey⟩ := hy
  obtain ⟨_,zz,ez⟩ := hz
  obtain rfl := pair_unique p yy (pair_grid p gy gy ad fc aa cc ac)
  obtain rfl := pair_unique p zz (pair_grid p gz gz ad fd aa dd ad')
  obtain rfl := op.cancel p.origin ((add _ _ _).mp ey) ((add _ _ _).mp ez)
  rcases (ordered_heat_square_sign p ab cc dd).mp (op.cancel p.origin ac ad') with eq|opp
  · subst d
    exact .inr (.inl (p.labels gz gy))
  obtain rfl := op.cancel p.origin opp ck
  exact .inr (.inr (p.labels gz gw))

/-- For a live radial endpoint there are at most two signs of the
    numerator and at most two rows for each sign in the fixed case.
    A fresh choice after excluding both pairs forces asymmetry. -/
theorem fr_axis_many (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (nx : ¬ Origin (Links K) x) (ot : ReadS K o x t)
    (h : ∀ S : X → Prop, Batch S → ∃ y s, ReadS K o y s ∧ ReadS K y x s ∧
      (∀ z, S z → ¬ SameRow (Links K) y z) ∧ Times (Links K) e f s s t) :
    ∃ u v a b, K u v a ∧ K v u b ∧ a≠b := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨a,_,hx,_⟩ := form_value p true x x
  have choose (S : X → Prop) (batch : Batch S) :
      (∃ i j k l, K i j k ∧ K j i l ∧ k≠l) ∨
      ∃ y u b, Projective.form (Links K) e true y x u ∧
        Projective.form (Links K) e true y y b ∧
        Times (Links K) e f u u a ∧ Times (Links K) e f b b a ∧
        (∀ z, S z → ¬ SameRow (Links K) y z) := by
    obtain ⟨y,s,oy,yx,free,ss⟩ := h S batch
    obtain ⟨u,ru,uy,_⟩ := form_value p true y x
    obtain ⟨b,_,hy,_⟩ := form_value p true y y
    rcases fr_axis_fixed r ru with hit|fu
    · exact .inl hit
    exact .inr ⟨y,u,b,uy,hy,fr_offset r hy hx uy fu oy yx,fr_height r hy hx oy ot ss,free⟩
  rcases choose _ (Release.single e) with hit|⟨y,u,b,uy,hy,uu,bb,_⟩
  · exact hit
  obtain ⟨w,first⟩ := fr_axis_two r rx nx hy uy
  have pair := Release.insert w (Release.single y)
  rcases choose _ pair with hit|⟨z,v,c,vz,hz,vv,cc,apart⟩
  · exact hit
  obtain rfl := ordered_heat_root_unique p ab (ca_height p anc hz) (ca_height p anc hy) cc bb
  rcases (ordered_heat_square_sign p ab uu vv).mp rfl with eq|uv
  · subst v
    exact (first z hz vz).resolve_right (fun g =>
      g.elim (apart y (.inl rfl)) (apart w (.inr rfl)))
  obtain ⟨l,second⟩ := fr_axis_two r rx nx hz vz
  rcases choose _ (Release.insert l (Release.insert z pair)) with hit|⟨j,k,d,kj,hj,kk,dd,away⟩
  · exact hit
  obtain rfl := ordered_heat_root_unique p ab (ca_height p anc hj) (ca_height p anc hy) dd bb
  rcases (ordered_heat_square_sign p ab uu kk).mp rfl with eq|uk
  · subst k
    exact (first j hj kj).resolve_right (fun g =>
      g.elim (away y (.inl (.inl (.inl rfl)))) (away w (.inl (.inl (.inr rfl)))))
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin uk uv
  exact (second j hj kj).resolve_right (fun g =>
    g.elim (away z (.inl (.inr rfl))) (away l (.inr rfl)))

#print axioms fr_axis_fixed
#print axioms fr_axis_first
#print axioms fr_axis_two
#print axioms fr_axis_many
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
