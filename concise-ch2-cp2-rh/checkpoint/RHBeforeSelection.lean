import RHOpposed
import RHCheckpoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop} {e : X}

section Forward
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
include ret

/-- A contact anywhere suffices for a unit. Recognition of a row
    holds even without a positive entry or a decision about emptiness. -/
theorem before_selection_point :
    ((∃ x y, Q x y) ↔ ∃ e, Q e e) ∧
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  have live (h : ∃ x y, Q x y) := opposed_inputs ⟨h,ret⟩
  have point (h : ∃ x y, Q x y) :
      ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
    obtain ⟨⟨i,ii⟩,all⟩ := live h
    obtain ⟨sym,_,norm,_⟩ := all i ii
    exact normalize_point sym norm
  refine ⟨⟨fun h => (live h).1,fun ⟨i,ii⟩ => ⟨i,i,ii⟩⟩,?_⟩
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  intro agree t
  exact ⟨fun xt => ((point ⟨x,t,xt⟩ k x).mpr agree t).mp xt,
         fun kt => ((point ⟨k,t,kt⟩ k x).mpr agree t).mpr kt⟩

/-- At every unit, derive the December 17 tests and the three motion
    laws together. The second mark is the same throughout. -/
theorem before_selection_at (ee : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have readings := unitrow_expand (axisread_extract (opposed_forward ret))
  have cells := table_cells (recenter_at readings ee).1
  have input := (opposed_inputs ⟨⟨e,e,ee⟩,ret⟩).2 e ee
  obtain ⟨sym,loop,reach,point,f,ff,see,each,forward⟩ := normalize_inputs input
  obtain ⟨rot,fe,inv,step,_⟩ := shared_motion
    ⟨sym,loop,reach,point,ff,see,each,forward⟩
  refine ⟨cells,f,ff,step,?_,each,(checkpoint_step.mp step).2,rot,fe,inv⟩
  have run := ((raw_whole sym loop).mp (self_return_iff.mp cells).2.2).1
  have one := spin_trials sym loop run rot fe step
  have quiet := (spin_quiet sym).mpr fe.1
  intro k x
  exact ((before_selection_point ret).2 k x).symm.trans
    (blank_same sym loop run ff quiet step one x k)

/-- The entire older input, with no appeal to existence, uniqueness
    or the rule for recording propositions in the solution. -/
theorem before_selection_tests (ee : Q e e) :
    (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  obtain ⟨cells,f,ff,step,turn,_⟩ := before_selection_at ret ee
  exact ⟨cells,f,ff,step,turn⟩

end Forward

/-- If each live row contacts itself, even the blank rows obey
    recognition. No symmetry or decision procedure is needed. -/
theorem before_selection_diagonal (loop : ∀ x y, Q x y → Q x x) :
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k := by
  suffices point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k from
    ⟨point,cancel_fixed point⟩
  intro k x
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨r|apart,agree⟩
  · exact r
  have blank : Origin Q k := by
    intro t kt
    have kk := loop k t kt
    exact apart ⟨k,kk,(agree k (.inl (fun _ => Iff.rfl))).mpr kk⟩
  exact fun t => agree t (.inr (fun ⟨u,ku,_⟩ => blank u ku))

/-- The same pair projects to two different readings with the same
    first coordinate. No endpoint test can repair this collision. -/
theorem before_selection_collision {f o d : X} (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (ee : Q e e) (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t) (de : Q d e) (df : Q d f) (dd : Q d d) :
    JointProjection Q d f e o ∧ JointProjection Q d f e e ∧
    PairLink Q e o e e ∧ ¬ Contact.Row Q o e ∧
    ¬ ∃ R : X → X → Prop, ∀ x k t, Q k t ↔ ∃ a b z, Origin Q a ∧
      PairLink Q x k b a ∧ PairLink Q b a x z ∧ Q t z ∧ R z x := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym df ff)
  have unit : Contact.A Q e e := .inl (fun _ => Iff.rfl)
  have left : JointProjection Q d f e o :=
    ⟨e,f,f,e,ee,ff,off,ee,same,unit,.inr (fun ⟨t,_,ot⟩ => zero t ot),
      (frame_directional sym).mpr (rb_shift_meet sym de ee),
      fun t et => ⟨fun ft => (off t et ft).elim,fun ot => (zero t ot).elim⟩⟩
  have right : JointProjection Q d f e e :=
    ⟨e,f,f,d,ee,ff,off,de,same,unit,unit,
      (frame_directional sym).mpr (rb_shift_meet sym dd (sym _ _ de)),
      (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))⟩
  have link := recenter_join (recenter_rev (pointlaw_edge left)) (pointlaw_edge right)
  have diff : ¬ Contact.Row Q o e := fun row => zero e ((row e).mpr ee)
  exact ⟨left,right,link,diff,fun ⟨_,h⟩ => diff (axisread_row h link)⟩

/-- Contact is nonempty intersection on the four subsets of a
    two-element set. The ambiguity occurs already at (union, second). -/
theorem before_selection_four :
    let Q (x y : Bool × Bool) := (x.1 = true ∧ y.1 = true) ∨ (x.2 = true ∧ y.2 = true)
    let e := (true,false)
    let f := (false,true)
    let o := (false,false)
    let d := (true,true)
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    JointProjection Q d f e o ∧ JointProjection Q d f e e ∧
    PairLink Q e o e e ∧ ¬ Contact.Row Q o e ∧
    ¬ ∃ R : (Bool × Bool) → (Bool × Bool) → Prop, ∀ x k t, Q k t ↔ ∃ a b z, Origin Q a ∧
      PairLink Q x k b a ∧ PairLink Q b a x z ∧ Q t z ∧ R z x := by
  intro Q e f o d
  have sym (x y : Bool × Bool) (h : Q x y) : Q y x :=
    h.elim (fun p => .inl ⟨p.2,p.1⟩) (fun p => .inr ⟨p.2,p.1⟩)
  have diag (x y : Bool × Bool) (h : Q x y) : Q x x :=
    h.elim (fun p => .inl ⟨p.1,p.1⟩) (fun p => .inr ⟨p.1,p.1⟩)
  have hit (x y : Bool × Bool) (h : Q x y) : Q x d :=
    h.elim (fun p => .inl ⟨p.1,rfl⟩) (fun p => .inr ⟨p.1,rfl⟩)
  have zero : Origin Q o := fun _ h =>
    h.elim (fun p => Bool.noConfusion p.1) (fun p => Bool.noConfusion p.1)
  have ee : Q e e := .inl ⟨rfl,rfl⟩
  have ff : Q f f := .inr ⟨rfl,rfl⟩
  have off : ∀ t, Contact.A Q e t → ¬ Q f t := by
    intro t et ft
    rcases et with row|apart
    · have ef := (row f).mp (sym _ _ ft)
      exact ef.elim (fun p => Bool.noConfusion p.2) (fun p => Bool.noConfusion p.1)
    exact apart ⟨d,hit _ _ ee,hit _ _ (sym _ _ ft)⟩
  obtain ⟨point,fixed⟩ := before_selection_diagonal diag
  exact ⟨point,fixed,before_selection_collision (d:=d) sym zero ee ff off
    (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩)⟩

/-- The reverse comparison can use the historical characterization.
    It is isolated from all three forward proofs above. -/
theorem before_selection_iff :
    ((∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ f, Q f f ∧
    (∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔
    Q e e ∧ ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  constructor
  · intro old
    obtain ⟨ee,read⟩ := checkpoint_same_unit.mp old
    exact ⟨ee,opposed_equivalent.mpr read⟩
  exact fun ⟨ee,ret⟩ => before_selection_tests ret ee

#print axioms before_selection_point
#print axioms before_selection_at
#print axioms before_selection_tests
#print axioms before_selection_diagonal
#print axioms before_selection_collision
#print axioms before_selection_four
#print axioms before_selection_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
