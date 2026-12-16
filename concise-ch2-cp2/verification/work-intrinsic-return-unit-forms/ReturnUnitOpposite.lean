import ReturnUnitCenter
import ReturnUnitCenterFlip
import ReturnUnitCenterAcross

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


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Incidence-only recovery of the nontrivial central action. The
    requirement that some row move excludes the identity everywhere. -/
def mg_opposite (Q : X → X → Prop) (x y : X) :=
  ∃ M, mg_center Q M ∧ (∃ a b, M a b ∧ ¬ SameRow Q a b) ∧ M x y

def mg_other (Q : X → X → Prop) (x y : X) :=
  ∃ z, mg_opposite Q y z ∧ Q x z

theorem mg_flip_seed (st : Start Q e f o) (r : cor_roots Q e f) :
    cf_seed Q e o (IntrinsicSum Q e) :=
  (cf_unmarked (pure_back_frames.mp ((pure_frame st).mp r))).2.2.2

theorem mg_law_on_names (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    mg_center_law Q o ∧ ∃ v, po_neg Q o e v ∧ ¬ SameRow Q e v := by
  obtain ⟨Y,R,G,E,F,O,st,r,_,de,dz,_,side⟩ :=
    pure_lift_chart (sgl_exact.mp fr) (sgl_iff.mp (sgl_literal.mp h))
  have p := st.1.spine
  have seed := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have law := mg_center_classify st
  have t := mg_flip_seed st r
  obtain ⟨v,ev⟩ := (cf_opposite seed).1.1.1 e
  have no {b} (neg : IntrinsicSum R E b O) (row : SameRow R E b) : False :=
    p.unit (((mg_negation_fixed p neg).mp row).symm ▸ p.origin)
  rcases side with d|d
  · obtain ⟨b,dv⟩ := d.left v
    exact ⟨mg_center_across d dz law,v,ev,fun w =>
      no ((ir_carry_sum d de dv dz).mp ev) (by
        intro y
        obtain ⟨x,xy⟩ := d.right y
        exact (d.edge de xy).symm.trans ((w x).trans (d.edge dv xy)))⟩
  obtain ⟨b,dv⟩ := d.left v
  have neg := (mi_sum t.1 (cf_opposite t).1).mp ((ir_carry_sum d de dv dz).mp ev)
  refine ⟨mg_center_across d dz (mg_center_flip st ((pure_frame st).mp r) law),v,ev,?_⟩
  intro w
  apply no neg
  apply (cf_rows t (cf_opposite t)).mp
  intro y
  obtain ⟨x,xy⟩ := d.right y
  exact (d.edge de xy).symm.trans ((w x).trans (d.edge dv xy))

theorem mg_negative (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    Equivalent (mg_opposite Q) (po_neg Q o) := by
  obtain ⟨law,v,m,ne⟩ := mg_law_on_names h fr
  have seed := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have all := (cf_opposite seed).1.1.1
  have c : mg_center Q (po_neg Q o) := (law _).mpr ⟨all,.inr (fun a => a)⟩
  intro x y
  refine ⟨?_,fun l => ⟨_,c,⟨e,v,m,ne⟩,l⟩⟩
  rintro ⟨N,g,⟨a,b,ab,d⟩,xy⟩
  exact ((law N).mp g).2.elim (fun f => (d (f ab)).elim) (fun f => f xy)

theorem mg_other_eq (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    Equivalent (mg_other Q) (po_flip Q o) :=
  fun _ y => exists_congr fun z => and_congr (mg_negative h fr y z) Iff.rfl


/-- The axis separation property survives the opposite operation. -/
theorem mg_other_axis (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M)
    (dist : DistinctAxis Q e) : DistinctAxis (mg_other Q) e := by
  have g := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have p := cf_opposite g
  have eq := mg_other_eq h fr
  intro x y rx row
  have ray : Radial (po_flip Q o) e x := by
    rcases rx with a|a
    · exact .inl a
    right
    rintro ⟨z,l,m⟩
    exact a ⟨z,(eq _ _).mpr l,(eq _ _).mpr m⟩
  exact dist ((cf_ray g p).mp ray) ((cf_rows g p).mp
    (fun t => (eq y t).symm.trans ((row t).trans (eq x t))))

/-- The center-defined opposite still has the original marked frame
    condition on the original carrier, for either polarity of the input. -/
theorem mg_returned (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M) :
    ∃ N, sgl_frame (mg_other Q) e o N ∧ ∀ D, pmv_pair (mg_other Q) D D → sgl_row (mg_other Q) e D := by
  obtain ⟨Y,R,G,E,F,O,st,r,dist,de,dz,_,side⟩ :=
    pure_lift_chart (sgl_exact.mp fr) (sgl_iff.mp (sgl_literal.mp h))
  have eq := mg_other_eq h fr
  have dist' : DistinctAxis (mg_other Q) e := mg_other_axis h fr dist
  have mark := (pure_frame st).mp r
  have ok := pure_datum st r
  rcases side with d|d
  · have b := po_carry d dz
    have bridge : Bridge (mg_other Q) (po_flip R O) G :=
      ⟨d.left,d.right,fun i j => (eq _ _).trans (b.edge i j)⟩
    obtain ⟨a,c⟩ := pure_back_flip st mark ok
    exact pure_back_transport bridge.flip de dz dist' a c
  have b := po_carry d dz
  have twice := mg_center_flip_twice (mg_flip_seed st r)
  have bridge : Bridge (mg_other Q) R G :=
    ⟨d.left,d.right,fun i j => (eq _ _).trans ((b.edge i j).trans (twice _ _))⟩
  exact pure_back_transport bridge.flip de dz dist' mark ok

theorem mg_again (h : Concise.ContactInput.datum Q) : Concise.ContactInput.datum (mg_other Q) := by
  obtain ⟨e,o,M,fr,_⟩ := sgl_literal.mp h
  exact sgl_literal.mpr ⟨e,o,mg_returned h fr⟩

/-- Two passes recover each incidence entry. -/
theorem mg_involutive (h : Concise.ContactInput.datum Q) :
    Equivalent (mg_other (mg_other Q)) Q := by
  obtain ⟨e,o,M,fr,_⟩ := sgl_literal.mp h
  obtain ⟨N,rev,_⟩ := mg_returned h fr
  have d := ex_equiv (mg_other_eq h fr)
  have t := mg_center_flip_twice (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  exact fun x y => (mg_other_eq (mg_again h) rev x y).trans
    (((po_carry d (o := o) rfl).edge rfl rfl).trans (t x y))

/-- The two tables have identical families of contact symmetries,
    including their non-functional bridges. -/
theorem mg_symmetries (h : Concise.ContactInput.datum Q) :
    Bridge (mg_other Q) (mg_other Q) D ↔ Bridge Q Q D := by
  obtain ⟨e,o,M,fr,_⟩ := sgl_literal.mp h
  have g := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have eq := mg_other_eq h fr
  refine Iff.trans ?_ (mg_center_flip_bridge g)
  exact ⟨fun d => ⟨d.left,d.right,fun i j =>
           (eq _ _).symm.trans ((d.edge i j).trans (eq _ _))⟩,
    fun d => ⟨d.left,d.right,fun i j => (eq _ _).trans ((d.edge i j).trans (eq _ _).symm)⟩⟩

theorem mg_distinct (h : Concise.ContactInput.datum Q) :
    ¬ Equivalent Q (mg_other Q) := by
  obtain ⟨e,o,M,fr,_⟩ := sgl_literal.mp h
  have g := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  obtain ⟨v,a,n⟩ := (mg_law_on_names h fr).2
  intro eq
  apply n
  intro t
  have z := (eq t e).trans ((mg_other_eq h fr t e).trans (cf_read g (cf_opposite g) a))
  exact ⟨fun hit => g.1 _ _ (z.mp (g.1 _ _ hit)),fun hit => g.1 _ _ (z.mpr (g.1 _ _ hit))⟩

#print axioms mg_opposite
#print axioms mg_other
#print axioms mg_flip_seed
#print axioms mg_law_on_names
#print axioms mg_negative
#print axioms mg_other_eq
#print axioms mg_other_axis
#print axioms mg_returned
#print axioms mg_again
#print axioms mg_involutive
#print axioms mg_symmetries
#print axioms mg_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
