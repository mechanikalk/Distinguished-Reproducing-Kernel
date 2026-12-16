import SignedDiagBinary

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

variable {M N : X → X → Prop} {L : X → X → X → Prop}

/-- The only comparison the two legs have to preserve together is
    the incidence relation. Equality of all labels is a conclusion. -/
theorem sd_conserve_iff (r : ReturnsAt K e f o) :
    LinkedPair K M N ↔ Covers M ∧ Covers N ∧ sd_commutes K M ∧
      ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v) := by
  constructor
  · intro m
    exact ⟨⟨m.1.1,m.1.2.1⟩,⟨m.2.1.1,m.2.1.2.1⟩,sd_commute_linked r m,m.link⟩
  rintro ⟨cm,cn,sym,keep⟩
  obtain ⟨a,ea⟩ := cm.1 e
  have sc := fun {x y} (xy : M x y) => sd_binary_scale r cm cn sym keep ea xy
  have na : ¬ Origin (Links K) a :=
    fun zero => r.spine.unit ((sd_binary_origin cn keep ea).mpr zero)
  obtain ⟨T,m⟩ := script_sign_linked_scale r (sc ea).1 na
  apply (sd_symmetry_iff r).mpr
  refine ⟨cm,cn,sym,?_⟩
  intro x y u v xu yv d
  obtain ⟨w,yw⟩ := m.2.1.1 y
  have row : SameRow (Links K) w v := by
    intro z
    obtain ⟨s,sz⟩ := cm.2 z
    exact (Iff.intro links_swap links_swap).trans
      ((m.link (sc sz) yw).symm.trans ((keep sz yv).trans (Iff.intro links_swap links_swap)))
  exact (m.2.2 (sc xu) yw d).1.trans
    (r.rows.2.2 (show SameRow (Links K) u u from fun _ => Iff.rfl) row d)

/-- For both signs all old entries, in both orders, survive the
    motion. Even the comparison at a pole is covered. -/
theorem sd_conserve_dual (du : Partners K L e f o)
    (cm : Covers M) (cn : Covers N) (sym : sd_commutes K M)
    (keep : ∀ {x y u v}, M x u → N y v → (Links K x y ↔ Links K u v))
    (xu : M x u) (yv : N y v) (d : X) :
    (K x y d ↔ K u v d) ∧ (K y x d ↔ K v u d) ∧
    (L x y d ↔ L u v d) ∧ (L y x d ↔ L v u d) := by
  have m := (sd_conserve_iff (datum_returns_at du.1)).mpr ⟨cm,cn,sym,keep⟩
  exact ⟨(m.2.2 xu yv d).1,(m.2.2 xu yv d).2,sd_pair_keep du m xu yv d,
    sd_pair_keep du m.swap yv xu d⟩

/-- A comparison between two raw tables. The initial point and the
    only label tested for conservation are determined by a constant row.
    The diagonal in the other table supplies the endpoints. -/
def sd_reproduce (K L : X → X → X → Prop) :=
  ∀ o e, ConstantRow K o e → ∀ x d, L x x d → d ≠ o →
    ∃ M N z, Covers M ∧ Covers N ∧ sd_commutes K M ∧
      (∀ {x y u v}, M x u → N y v → (K x y o ↔ K u v o)) ∧ M e z ∧ M z d

theorem sd_conserve_history (du : Partners K L e f o) :
    sd_reproduce K L ↔ script_sign_history K := by
  have r := datum_returns_at du.1
  have g := r.source.diagonal.1
  constructor
  · intro test
    apply (sd_pair_labels du).mpr
    intro x d _ cell nd
    obtain ⟨M,N,z,cm,cn,sym,keep,ez,zd⟩ :=
      test o e g.unit x d cell (fun h => nd (h.symm ▸ r.spine.origin))
    refine ⟨M,N,z,(sd_conserve_iff r).mpr ⟨cm,cn,sym,?_⟩,ez,zd⟩
    exact fun a b => (g.zero_label _ _).trans ((keep a b).trans (g.zero_label _ _).symm)
  intro hist u b row x d cell nd
  have zero : Origin (Links K) u := by
    intro y link
    obtain ⟨v,w,kv,hv⟩ := (datum_links r.datum _ _).mp link
    obtain rfl := datum_functional r.datum _ _ _ _ kv (row y)
    exact r.spine.origin u (.inr ⟨_,w,row o,hv⟩)
  obtain rfl := r.spine.pin zero
  obtain rfl := datum_functional r.datum _ _ _ _ (row u) (r.1.1 u)
  obtain ⟨t,_,out⟩ := sd_pair_column r ((sd_pair_dual du _ _ _).mp cell)
  obtain ⟨M,N,z,m,ez,zd⟩ := (contact_labels r).mp hist d ⟨_,_,out⟩ (fun h => nd (r.spine.pin h))
  obtain ⟨cm,cn,sym,_⟩ := (sd_conserve_iff r).mp m
  exact ⟨M,N,z,cm,cn,sym,fun a b => (m.2.2 a b u).1,ez,zd⟩

#print axioms sd_conserve_iff
#print axioms sd_conserve_dual
#print axioms sd_reproduce
#print axioms sd_conserve_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
