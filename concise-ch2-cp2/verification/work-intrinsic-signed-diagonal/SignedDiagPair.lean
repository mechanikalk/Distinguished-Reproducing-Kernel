import SignedDiagNegative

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

variable {L : X → X → X → Prop} {M N : X → X → Prop}

theorem sd_pair_dual (du : Partners K L e f o) :
    Agree L (Dual (Links K) e false) := by
  have neg := (partners_iff.mp du).2.2.2.2
  exact fun i j k => (neg i j k).trans ((datum_links du.1).dual e false i j k).symm

/-- Whole-table conservation on the compact side implies conservation
    on the reciprocal sign, including at the pole. -/
theorem sd_pair_keep (du : Partners K L e f o) (m : LinkedPair K M N)
    (xu : M x u) (yv : N y v) (d : X) : L x y d ↔ L u v d := by
  have r := datum_returns_at du.1
  have ag := sd_pair_dual du
  have same := probe_pair r.spine (r.source.paired_probes m xu yv)
  refine (ag _ _ _).trans (Iff.trans ?_ (ag _ _ _).symm)
  exact exists_congr fun _ => and_congr (exists_congr fun i => and_congr (same i) Iff.rfl) Iff.rfl

/-- Every negative-sign label occurs among the compact outputs,
    including zero, even without any subdivision hypothesis. -/
theorem sd_pair_column (r : ReturnsAt K e f o) (cell : Dual (Links K) e false x y d) :
    ∃ t, Radial (Links K) e t ∧ K t e d := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have mul := p.incidence.projective_times p.moves
  obtain ⟨a,_,c,cu,alt⟩ := cell
  apply (contact_label_column r d).mp
  rcases alt with zero|inv
  · exact contact_label_cube r (((p.pin zero.1).trans (p.pin zero.2).symm) ▸ cu :
      Cube (Links K) e a d)
  have na := fun h => (live_factors p inv p.unit).1 ((compact_cube_zero p cu).mpr h)
  obtain ⟨b,u,v⟩ := cu
  have aa := (mul _ _ _).mp u
  have ba := (mul _ _ _).mp v
  obtain ⟨j,rj,_,aj,_,_⟩ := p.two_sided_inverse (product_axes aa).1 na
  obtain ⟨k,jj⟩ := p.product rj rj
  obtain ⟨l,kj⟩ := p.product (product_axis jj) rj
  have bk := product_rectangle p ab aa jj aj aj (p.unit_left (.inl rfl))
  have cl := product_rectangle p ab ba kj bk aj (p.unit_left (.inl rfl))
  have ld := p.cancel_right (live_factors p inv p.unit).1 (ab cl) (ab ((mul _ _ _).mp inv))
  exact contact_label_cube r ⟨k,(mul _ _ _).mpr jj,(mul _ _ _).mpr (ld ▸ kj)⟩

theorem sd_pair_labels (du : Partners K L e f o) :
    script_sign_history K ↔ ∀ x d, Radial (Links K) e x → L x x d → ¬ Origin (Links K) d →
      ∃ M N z, LinkedPair K M N ∧ M e z ∧ M z d := by
  have r := datum_returns_at du.1
  have ag := sd_pair_dual du
  constructor
  · intro h x d _ cell nd
    obtain ⟨t,_,k⟩ := sd_pair_column r ((ag _ _ _).mp cell)
    exact (contact_labels r).mp h d ⟨_,_,k⟩ nd
  intro test
  apply (sd_negative_history r).mpr
  intro x d rx cell nd
  obtain ⟨M,N,z,m,ez,zd⟩ := test x d rx ((ag _ _ _).mpr cell) nd
  have zz := contact_label_square r m ez zd
  have p := r.spine
  obtain ⟨T,g,et⟩ := p.moves.dilations z (product_axes zz).1
  obtain ⟨w,zw⟩ := g.total z
  have sq := scaled_value p (g.ray et)
    (show ProjectiveScale (Links K) e z z w from ⟨g.ray et,T,w,g,et,zw,fun _ => Iff.rfl⟩)
  exact ⟨T,z,g,et,p.incidence.rays.single sq zz ▸ zw⟩

/-- The pair of bare tables suffices. The input contains no marks,
    signed formula, operation, incidence relation or thermal parameter.
    Both the output and the middle point occur on the compact side. -/
theorem sd_pair_unmarked (du : Partners K L e f o) :
    script_sign_history K ↔
    ∃ o' e', ConstantRow K o' e' ∧ ∀ x d, L x x d → d=o' ∨
      ∃ M N z u v, LinkedPair K M N ∧ M e' z ∧ M z d ∧ K u e' z ∧ K v e' d ∧
        ∀ i j a b t, M i a → N j b → (L i j t ↔ L a b t) ∧ (L j i t ↔ L b a t) := by
  have r := datum_returns_at du.1
  have p := r.spine
  constructor
  · intro h
    refine ⟨o,e,r.1.1,?_⟩
    intro x d cell
    have raw := (sd_pair_dual du x x d).mp cell
    rcases p.split (sd_negative_axis p raw) with zero|nd
    · exact .inl (p.pin zero)
    obtain ⟨v,_,out⟩ := sd_pair_column r raw
    have hd : LabelUse K d := ⟨v,e,out⟩
    obtain ⟨M,N,z,m,ez,zd⟩ := (contact_labels r).mp h d hd nd
    obtain ⟨u,_,mid⟩ := contact_label_intermediate r hd m ez zd
    exact .inr ⟨M,N,z,u,v,m,ez,zd,mid,out,fun _ _ _ _ t ia jb =>
      ⟨sd_pair_keep du m ia jb t,sd_pair_keep du m.swap jb ia t⟩⟩
  rintro ⟨u,b,row,test⟩
  have zero : Origin (Links K) u := by
    intro y link
    obtain ⟨v,w,kv,hv⟩ := (datum_links r.datum _ _).mp link
    obtain rfl := datum_functional r.datum _ _ _ _ kv (row y)
    exact p.origin u (.inr ⟨_,w,row o,hv⟩)
  obtain rfl := p.pin zero
  obtain rfl := datum_functional r.datum _ _ _ _ (row u) (r.1.1 u)
  apply (sd_pair_labels du).mpr
  intro x d _ cell live
  rcases test x d cell with eq|⟨M,N,z,_,_,m,ez,zd,_⟩
  · exact (live (eq.symm ▸ r.spine.origin)).elim
  exact ⟨M,N,z,m,ez,zd⟩

#print axioms sd_pair_dual
#print axioms sd_pair_keep
#print axioms sd_pair_column
#print axioms sd_pair_labels
#print axioms sd_pair_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
