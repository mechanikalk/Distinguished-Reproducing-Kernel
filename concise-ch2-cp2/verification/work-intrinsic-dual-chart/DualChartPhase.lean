import DualChartChart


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

/-- Twice the pairing obtained from a triple of interior readings. -/
def dc_double (Q : X → X → Prop) (e u v i : X) :=
  ∃ a b c h t, dc_probe Q e u v a b c ∧ dc_reading Q e a b c h ∧
    Projective.plus Q e e e t ∧ Projective.times Q e t h i

/-- Observe both orders. The product and sum tests do not mention
    conjugation or operators. -/
def dc_phase (Q : X → X → Prop) (e o i j : X) :=
  ∃ u v, UnitInterior Q u ∧ UnitInterior Q v ∧ dc_double Q e u v i ∧ dc_double Q e v u j ∧
    Projective.times Q e i j e ∧ Projective.plus Q e i j o

theorem dc_double_exists (r : ReturnsAt K e f o) (iu : UnitInterior (Links K) u) (v : X) :
    ∃ i, dc_double (Links K) e u v i := by
  obtain ⟨p,_,_⟩ := geometry r
  obtain ⟨a,b,c,pr⟩ := dc_probe_exists r iu v
  obtain ⟨h,_,uv,_⟩ := pair_value p u v
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  obtain ⟨i,th⟩ := p.product two.1 uv.1
  exact ⟨i,a,b,c,h,t,pr,(dc_read r pr).mp uv,(p.incidence.projective_plus p.moves _ _ _).mpr two,
    (p.incidence.projective_times p.moves _ _ _).mpr th⟩

theorem dc_reverse (r : ReturnsAt K e f o)
    (g : dc_double (Links K) e u v i) (m : dc_double (Links K) e v u j) :
    Adjoint (Links K) e f i j := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,_,pr,a,two,c⟩ := g
  obtain ⟨_,_,_,_,_,rev,b,two',d⟩ := m
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have sum := (add _ _ _).mp two
  obtain rfl := (Seed.moves p.incidence p.moves).single p.origin sum ((add _ _ _).mp two')
  have fixed := norm_square_fixed p (square_sum p anc (unit_square p) (unit_square p) sum)
  exact fixed.product p (pair_hermitian p ((dc_read r pr).mpr a) ((dc_read r rev).mpr b))
    ((mul _ _ _).mp c) (ab ((mul _ _ _).mp d))

theorem dc_output (r : ReturnsAt K e f o) (obs : dc_phase (Links K) e o i j) :
    Cycle.OrthogonalOutputs K i j := by
  obtain ⟨_,_,_,_,a,b,prod,sum⟩ := obs
  have p := r.spine
  exact (Cycle.output_iff r).mpr ⟨dc_reverse r a b,
    (p.incidence.projective_times p.moves _ _ _).mp prod,
    (p.incidence.projective_plus p.moves _ _ _).mp sum⟩

/-- For every normalized image pair of i and the unit, and every
    choice of their three readings, the decoded value is i/2. -/
theorem dc_half (r : ReturnsAt K e f o) (out : Cycle.OrthogonalOutputs K i j)
    (g : dc_map (Links K) e i u) (m : dc_map (Links K) e e v)
    (pr : dc_probe (Links K) e u v a b c) :
    ∃ h t, dc_reading (Links K) e a b c h ∧ Projective.plus (Links K) e e e t ∧
      Projective.times (Links K) e t h i := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨ij,prod,_⟩ := (Cycle.output_iff r).mp out
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have add := (p.incidence.projective_plus p.moves _ _ _).mpr two
  have ii := line_pair p ij.radial ij prod
  have ie := p.unit_pair ij.radial
  obtain ⟨d,rd,su⟩ := g
  obtain ⟨k,rk,sv⟩ := m
  obtain ⟨sd,dd⟩ := (dc_root_iff r
    (show Projective.form (Links K) e true i i t from ⟨e,ii,add⟩)).mp rd
  obtain ⟨sk,kk⟩ := (dc_root_iff r
    (show Projective.form (Links K) e true e e t from ⟨e,p.unit_pair re,add⟩)).mp rk
  obtain rfl := ordered_heat_root_unique p ab sd sk dd kk
  obtain ⟨h,_,uv,_⟩ := pair_value p u v
  obtain ⟨_,th⟩ := p.product two.1 uv.1
  obtain rfl := pair_unique p ie (dc_gram p ab su sv (norm_square_fixed p sd) uv dd th)
  exact ⟨h,t,(dc_read r pr).mp uv,add,(p.incidence.projective_times p.moves _ _ _).mpr th⟩

/-- Without the response law, a represented norm equal to one half
    already suffices. Both points have this norm, and u = i v. -/
theorem dc_half_pair (r : ReturnsAt K e f o) (out : Cycle.OrthogonalOutputs K i j) :
    ∃ u v w, UnitInterior (Links K) u ∧ UnitInterior (Links K) v ∧
      Projective.pairing (Links K) e u u w ∧ Projective.pairing (Links K) e v v w ∧
      Projective.plus (Links K) e w w e ∧ ProjectiveScale (Links K) e i v u ∧
      dc_double (Links K) e u v i := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨ij,prod,_⟩ := (Cycle.output_iff r).mp out
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have st := square_sum p anc (unit_square p) (unit_square p) two
  have nt := norm_sum_live p (unit_square p) (unit_square p) p.unit two
  obtain ⟨w,rw,nw,tw,_,_⟩ := p.two_sided_inverse two.1 nt
  have sw := square_inverse p (unit_central ab) st tw
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have half := (add _ _ _).mpr (p.right_dist two (p.unit_left rw) (p.unit_left rw) tw)
  have inside {z} (zz : Projective.pairing (Links K) e z z w) :=
    (unit_interior_iff p anc z).mpr ⟨w,⟨w,zz,half⟩,sw,nw⟩
  obtain ⟨v,vv,_⟩ := perpendicular_square p anc e sw
  have ni := (live_factors p ((mul _ _ _).mpr prod) p.unit).1
  obtain ⟨_,pair⟩ := script_sign_linked_scale r ij.radial ni
  obtain ⟨u,sc⟩ := pair.1.1 v
  obtain ⟨h,iw⟩ := p.product ij.radial rw
  obtain ⟨_,jw⟩ := p.product ij.1 rw
  have uv := scale_pairing_left p sc vv iw
  obtain ⟨_,_,vu,_⟩ := pair_value p v u
  obtain rfl := adjoint_unique p (pair_hermitian p uv vu)
    (ij.product p (norm_square_fixed p sw) iw (ab jw))
  have uu := scale_pairing_left p sc vu (mul_chain p prod jw (p.unit_left rw))
  obtain ⟨a,b,c,pr⟩ := dc_probe_exists r (inside uu) v
  have th := ab (p.associate iw (ab tw) (p.unit_right ij.radial))
  exact ⟨u,v,w,inside uu,inside vv,uu,vv,half,sc,a,b,c,h,t,pr,(dc_read r pr).mp uv,
    (add _ _ _).mpr two,(mul _ _ _).mpr th⟩

theorem dc_phase_iff (r : ReturnsAt K e f o) :
    Cycle.OrthogonalOutputs K i j ↔ dc_phase (Links K) e o i j := by
  obtain ⟨p,_,_⟩ := geometry r
  refine ⟨?_,dc_output r⟩
  intro out
  obtain ⟨ij,prod,sum⟩ := (Cycle.output_iff r).mp out
  obtain ⟨u,v,_,iu,iv,_,_,_,_,fst⟩ := dc_half_pair r out
  obtain ⟨z,snd⟩ := dc_double_exists r iv u
  obtain rfl := adjoint_unique p ij (dc_reverse r fst snd)
  exact ⟨u,v,iu,iv,fst,snd,(p.incidence.projective_times p.moves _ _ _).mpr prod,
    (p.incidence.projective_plus p.moves _ _ _).mpr sum⟩

#print axioms dc_double
#print axioms dc_phase
#print axioms dc_double_exists
#print axioms dc_reverse
#print axioms dc_output
#print axioms dc_half
#print axioms dc_half_pair
#print axioms dc_phase_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
