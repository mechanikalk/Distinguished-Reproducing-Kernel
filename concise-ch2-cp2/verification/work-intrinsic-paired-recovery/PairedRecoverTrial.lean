import PairedRecoverNormalize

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}


/-- The repeated motion fixes the sign at its own middle point.
    Its endpoint is fixed under the adjoint. Its middle norm is
    therefore equal or opposite to that endpoint. -/
theorem pr_one_middle (p : Spine Q e f o) (ab : Abelian Q e f)
    (zz : Times Q e f z z a) (hit : Q e a) :
    Adjoint Q e f a a ∧ (Q z z ∨
      (ContactUnit Q z ∧ ∃ k, Adjoint Q e f z k ∧ Plus Q e f z k o)) := by
  have rz := (product_axes zz).1
  have ra := product_axis zz
  obtain ⟨s,es,ss⟩ := prc_edge_fixed p ⟨e,a,hit⟩
  have ae := p.symmetric hit
  have sa : a=s := ((p.pencil ra (fun t => t e ae) s).mpr ss.1).resolve_right
    (fun none => none ⟨e,ae,p.symmetric es⟩)
  subst s
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨k,_,adj,zk,tt⟩ := script_sign_norm_product p ab zz ss aa
  refine ⟨ss,?_⟩
  rcases (ordered_heat_square_sign p ab aa tt).mp rfl with eq|neg
  · exact .inl ((pair_hit p (line_pair p rz adj zk)).mpr (eq ▸ hit))
  have op := Seed.moves p.incidence p.moves
  obtain ⟨c,zc⟩ := op.solve p.origin rz (zero_axis p.origin)
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr zc).2.1
  obtain ⟨_,ck⟩ := p.product rc adj.1
  have eq := op.cancel p.origin (p.right_dist zc zk ck (p.times_zero_left adj.1))
    (op.commute p.origin neg)
  have cz := (pair_hit p (line_pair p rc adj (eq ▸ ck : Times Q e f c k a))).mpr hit
  have na : ¬ Origin Q a := fun h => h e ae
  have nz := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr zz) na).1
  obtain ⟨_,m⟩ := p.product rc rz
  have nk := op.cancel p.origin (p.right_dist zc zz m (p.times_zero_left rz)) neg
  have kc : c=k := p.cancel_right nz (nk ▸ m) (ab zk)
  exact .inr ⟨⟨_,c,half_turn p,half_of_sum p zc,p.symmetric cz⟩,k,adj,kc ▸ zc⟩

/-- One absent diagonal suffices, provided the motion determines
    which point to test. That point is itself a contact unit. -/
theorem pr_one_square (p : Spine Q e f o) (rep : pr_repeat Q e)
    (sq : Times Q e f z z a) (hit : Q e a) (free : ¬ Q z z) :
    ContactUnit Q z :=
  (pr_one_middle p (pr_arithmetic p rep).1 sq hit).2.resolve_left free |>.1

/-- The motion at the recorded midpoint computes its own square. -/
theorem pr_trial_square (p : Spine Q e f o) (t : pr_trial Q e z a) :
    Times Q e f z z a := by
  obtain ⟨M,N,m,n,read,ez,za⟩ := t
  have g := pr_parallel p.symmetric m n read
  have oo := pr_fixes p.origin (fun r s => p.axis r s) m n read
  exact p.parallel_product g oo ez (p.parallel_axis g oo (.inl rfl) ez) za

/-- The same trial gives both scalar adjoint signs before changing
    the working mark. Its endpoint is fixed and its midpoint is skew. -/
theorem pr_trial_adjoint (p : Spine Q e f o) (test : pr_repeat Q e) (t : pr_trial Q e z a)
    (hit : Q e a) (free : ¬ Q z z) :
    Adjoint Q e f a a ∧ ContactUnit Q z ∧ ∃ k, Adjoint Q e f z k ∧ Plus Q e f z k o := by
  obtain ⟨fixed,sign⟩ := pr_one_middle p (pr_arithmetic p test).1 (pr_trial_square p t) hit
  exact ⟨fixed,sign.resolve_left free⟩

/-- The observed midpoint is a contact unit. It can serve as the
    new mark for the compact and reciprocal comparisons. -/
theorem pr_trial_normal (p : Spine Q e f o) (test : pr_repeat Q e) (t : pr_trial Q e z a)
    (hit : Q e a) (free : ¬ Q z z) :
    Radial Q e z ∧ ContactUnit Q z ∧ ∃ c, Start Q z c o ∧ sd_probe_repeat Q z := by
  have sq := pr_trial_square p t
  have rz := (product_axes sq).1
  have contact := pr_one_square p test sq hit free
  have normal := axial_normal p rz ((contact_iff p).mp contact)
  have nz : ¬ Origin Q z := by
    obtain ⟨_,_,_,_,_,h⟩ := id normal
    exact fun g => g _ (p.symmetric h)
  obtain ⟨c,s⟩ := remark_spine p rz nz
  have st := start_iff.mpr ((commute_presents s).mpr ⟨normal,pr_commute p test⟩)
  exact ⟨rz,contact,c,st,(sd_raw_iff st).mpr (pr_local p test)⟩

/-- One non-loop at the midpoint of a trial ending in contact is
    equivalent here to an edge and loop-freedom on the axis. -/
theorem pr_trial_iff (p : Spine Q e f o) (test : pr_repeat Q e) :
    (∃ z a, pr_trial Q e z a ∧ Q e a ∧ ¬ Q z z) ↔
    (∃ x y, Q x y) ∧ (∀ x, Radial Q e x → ¬ Q x x) := by
  constructor
  · rintro ⟨z,a,t,hit,free⟩
    obtain ⟨_,_,_,st,_⟩ := pr_trial_normal p test t hit free
    have s := st.1.spine
    obtain ⟨b,c⟩ := (commute_presents s).mp (start_iff.mp st)
    exact ⟨⟨_,_,hit⟩,fun x _ => prc_free s b ((commute_abelian s).mp c) x⟩
  rintro ⟨edge,free⟩
  obtain ⟨a,hit,adj⟩ := prc_edge_fixed p edge
  obtain ⟨z,t⟩ := test a adj.1 (fun h => h _ (p.symmetric hit))
  exact ⟨z,a,t,hit,free z (product_axes (pr_trial_square p t)).1⟩

#print axioms pr_trial_adjoint
#print axioms pr_trial_square
#print axioms pr_trial_normal
#print axioms pr_trial_iff
#print axioms pr_one_middle
#print axioms pr_one_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
