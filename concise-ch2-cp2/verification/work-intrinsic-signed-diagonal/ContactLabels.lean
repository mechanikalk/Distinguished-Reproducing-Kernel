import JointEntry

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

variable {a d z : X} {M N : X → X → Prop}

/-- Every label, wherever it occurred, also occurs with the unit as
    its second input and a point of the axis as its first input. -/
theorem contact_label_column (r : ReturnsAt K e f o) (d : X) :
    LabelUse K d ↔ ∃ x, Radial (Links K) e x ∧ K x e d := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry r
  constructor
  · rintro ⟨u,v,k⟩
    obtain ⟨a,_,b,s,t⟩ := (ag _ _ _).mp k
    have ra := (product_axes ((p.incidence.projective_times p.moves _ _ _).mp s)).1
    obtain ⟨x,h⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) ra
    exact ⟨x,((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1,
      (ag _ _ _).mpr ⟨_,p.unit_form h,b,s,t⟩⟩
  rintro ⟨x,_,h⟩
  exact ⟨x,e,h⟩

/-- All recovered cubes are actual readings. -/
theorem contact_label_cube (r : ReturnsAt K e f o) (cu : Cube (Links K) e a d) :
    LabelUse K d := by
  obtain ⟨p,_,_,ag⟩ := Release.geometry r
  obtain ⟨b,s,t⟩ := cu
  have ra := (product_axes ((p.incidence.projective_times p.moves _ _ _).mp s)).1
  obtain ⟨x,h⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) ra
  exact ⟨x,e,(ag _ _ _).mpr ⟨_,p.unit_form h,b,s,t⟩⟩

/-- If z² = a³ and a is live, then b = z/a has b² = a and b³ = z.
    The root belongs to the output range even if that range is proper. -/
theorem contact_label_divide (p : Spine Q e f o) (ab : Abelian Q e f)
    (na : ¬ Origin Q a) (cu : Cube Q e a d) (zz : Times Q e f z z d) :
    ∃ b, Times Q e f b b a ∧ Cube Q e b z := by
  obtain ⟨k,sq,cub⟩ := cu
  have mul := p.incidence.projective_times p.moves
  have aa := (mul _ _ _).mp sq
  have ka := (mul _ _ _).mp cub
  obtain ⟨b,rb,ba,_⟩ := p.divide_right (product_axes aa).1 na (product_axes zz).1
  obtain ⟨_,bb⟩ := p.product rb rb
  have eq := p.cancel_right (p.product_nonzero na na aa)
    (product_rectangle p ab bb aa ba ba zz) (ab ka)
  have root : Times Q e f b b a := eq ▸ bb
  exact ⟨b,root,a,(mul _ _ _).mpr root,(mul _ _ _).mpr (ab ba)⟩

/-- A two-step transition in a single linked motion reads a square
    at the unit. No scalar root appears in the motion request. -/
theorem contact_label_square (r : ReturnsAt K e f o)
    (m : LinkedPair K M N) (ez : M e z) (zd : M z d) : Times (Links K) e f z z d := by
  have p := r.spine
  obtain ⟨rz,_,sc⟩ := script_sign_linked_read r m ez
  obtain ⟨_,zz⟩ := p.product rz rz
  have rd := OrbitTest.axis_motion p m rz zd
  have same := (ordered_scale_square p zz).mpr ⟨z,sc _ _ ez,sc _ _ zd⟩
  exact ordered_scale_unique p p.unit same (ordered_central_mark p rd) (fun _ => Iff.rfl) ▸ zz

/-- Every intermediate point of a successful transition to a printed
    label is itself printed in the unit column. -/
theorem contact_label_intermediate (r : ReturnsAt K e f o) (hd : LabelUse K d)
    (m : LinkedPair K M N) (ez : M e z) (zd : M z d) :
    ∃ x, Radial (Links K) e x ∧ K x e z := by
  obtain ⟨p,_,ab,ag⟩ := Release.geometry r
  obtain ⟨u,v,k⟩ := hd
  obtain ⟨a,_,b,s,t⟩ := (ag _ _ _).mp k
  have nd : ¬ Origin (Links K) d := fun h => p.unit ((m.zero ez).mpr ((m.zero zd).mpr h))
  have na := Temperature.live_right p ((p.incidence.projective_times p.moves _ _ _).mp t) nd
  obtain ⟨_,_,cz⟩ := contact_label_divide p ab na ⟨b,s,t⟩ (contact_label_square r m ez zd)
  exact (contact_label_column r z).mp (contact_label_cube r cz)

/-- It suffices to repeat one linked transition to each live output.
    There is no quantification over histories or over old motions. -/
theorem contact_labels (r : ReturnsAt K e f o) :
    script_sign_history K ↔ ∀ d, LabelUse K d → ¬ Origin (Links K) d →
      ∃ M N z, LinkedPair K M N ∧ M e z ∧ M z d := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  apply (script_sign_history_iff r).trans
  constructor
  · rintro joint d ⟨u,v,k⟩ nd
    have rd := Range.paired_output r k
    obtain ⟨N,n⟩ := script_sign_linked_scale r rd nd
    exact (script_sign_one_iff r p.unit).mp joint d ⟨_,N,n,ordered_central_mark p rd⟩
  intro half
  apply script_sign_from_squares r
  intro a ra
  rcases p.split ra with h|na
  · obtain rfl := p.pin h
    exact ⟨_,p.times_zero_left ra⟩
  obtain ⟨b,aa⟩ := p.product ra ra
  obtain ⟨d,ba⟩ := p.product (product_axis aa) ra
  have mul := p.incidence.projective_times p.moves
  have cu : Cube (Links K) e a d := ⟨b,(mul _ _ _).mpr aa,(mul _ _ _).mpr ba⟩
  obtain ⟨_,_,_,m,ez,zd⟩ :=
    half d (contact_label_cube r cu) (p.product_nonzero (p.product_nonzero na na aa) na ba)
  obtain ⟨t,tt,_⟩ := contact_label_divide p ab na cu (contact_label_square r m ez zd)
  exact ⟨t,tt⟩

/-- All old entries can be tested using just the constant row and its
    output column. The new point is also an output of that column.
    Neither the origin nor the unit needs to be named in the test. -/
theorem contact_label_unmarked (r : ReturnsAt K e f o) :
    script_sign_history K ↔
      ∃ u b, ConstantRow K u b ∧ ∀ x d, K x b d → d=u ∨
        ∃ M N z y, LinkedPair K M N ∧ M b z ∧ M z d ∧ K y b z := by
  apply (contact_labels r).trans
  constructor
  · intro half
    refine ⟨o,e,r.1.1,?_⟩
    intro x d h
    rcases r.spine.split (Range.paired_output r h) with zero|live
    · exact .inl (r.spine.pin zero)
    have used : LabelUse K d := ⟨x,e,h⟩
    obtain ⟨M,N,z,m,ez,zd⟩ := half d used live
    obtain ⟨y,_,k⟩ := contact_label_intermediate r used m ez zd
    exact .inr ⟨M,N,z,y,m,ez,zd,k⟩
  rintro ⟨u,b,row,half⟩
  have zero : Origin (Links K) u := by
    intro y link
    obtain ⟨v,w,kv,hv⟩ := (datum_links r.datum _ _).mp link
    obtain rfl := datum_functional r.datum _ _ _ _ kv (row y)
    exact r.spine.origin u (.inr ⟨_,w,row o,hv⟩)
  obtain rfl := r.spine.pin zero
  obtain rfl := datum_functional r.datum _ _ _ _ (row u) (r.1.1 u)
  intro d used live
  obtain ⟨x,_,h⟩ := (contact_label_column r d).mp used
  rcases half x d h with eq|⟨M,N,z,_,m,ez,zd,_⟩
  · exact (live (eq.symm ▸ r.spine.origin)).elim
  exact ⟨M,N,z,m,ez,zd⟩

#print axioms contact_label_column
#print axioms contact_label_cube
#print axioms contact_label_divide
#print axioms contact_label_square
#print axioms contact_label_intermediate
#print axioms contact_labels
#print axioms contact_label_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
