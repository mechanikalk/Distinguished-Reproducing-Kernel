import NativeHomogeneousStrip

/-! Shear paths measure the determinant of the two shifted pairing columns and three rectangles. The same nonzero diagonal rectangle normalizes both readings. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ShearRectangle (Q : X → X → Prop) (e f x y z : X) :=
  ∃ o u v, Origin Q o ∧ Grid Q e f x o u ∧ Grid Q e f o y v ∧ Strip Q e f u v z

def ShearBalance (Q : X → X → Prop) (e f : X) (H : X → X → X → Prop) (x y q t : X) :=
  ∃ u v a b g j d c l, H x x u ∧ H y y v ∧ H x y a ∧ H y x b ∧
    Grid Q e f u a g ∧ Grid Q e f b v j ∧
    ShearRectangle Q e f u v d ∧ ¬ Origin Q d ∧
    ShearRectangle Q e f a b c ∧ Strip Q e f g j l ∧
    ShearRectangle Q e f q d l ∧ ShearRectangle Q e f t d c

def ShearMeasure (Q : X → X → Prop) (e f o x y q t : X) :=
  ShearBalance Q e f (RowFactor Q e f o) x y q t

def ShearOpposite (Q : X → X → Prop) (e f o x y q t : X) :=
  ShearBalance Q e f (OppositeFactor Q e f o) x y q t

def ShearQuadrance (Q : X → X → Prop) (e f o x y q : X) :=
  ∃ t, ShearMeasure Q e f o x y q t

def ShearSpread (Q : X → X → Prop) (e f o x y t : X) :=
  ∃ q, ShearMeasure Q e f o x y q t

def ShearGraph (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  Agree A (ShearQuadrance Q e f o) ∨ Agree A (ShearSpread Q e f o)

variable (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
include p a c

omit a in
theorem shear_rectangle (x y z : X) :
    ShearRectangle Q e f x y z ↔ AreaProduct Q e f x y z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (strip_iff p c _ _ _)))

theorem shear_metric {sign : Bool} (val : Agree A (Projective.form Q e sign)) (x y q t : X) :
    ShearBalance Q e f A x y q t ↔ Projective.metric Q e sign x y q t := by
  have r := shear_rectangle p c
  refine Iff.trans ?_ (direct_gram p a sign x y q t)
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr (val _ _ _) (and_congr (val _ _ _) (and_congr (val _ _ _) (and_congr (val _ _ _)
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (r _ _ _) (and_congr Iff.rfl
    (and_congr (r _ _ _) (and_congr (strip_iff p c _ _ _) (and_congr (r _ _ _) (r _ _ _)))))))))))

theorem shear_balance {sign : Bool} (val : Agree A (Projective.form Q e sign)) (x y q t : X) :
    ShearBalance Q e f A x y q t ↔ PointBalance Q e o A x y q t := by
  have axis {x y z} (h : A x y z) : Radial Q e z := by
    obtain ⟨_,r,_,only⟩ := form_value p sign x y
    exact (only _ ((val _ _ _).mp h)).symm ▸ r
  exact (shear_metric p a c val x y q t).trans ((point_balance p axis val _ _ _ _).trans
    (read_gram p a (fun _ _ _ => Iff.rfl) _ _ _ _)).symm

omit c in
theorem shear_other_factor : Agree (OppositeFactor Q e f o) (Projective.form Q e false) := by
  intro x y z
  constructor
  · rintro ⟨_,s,g⟩
    obtain ⟨_,_,k,_⟩ := form_value p false x y
    exact other_shift p ((point_shift p _ _ _).mp s) k ((row_factor p a _ _ _).mp g) ▸ k
  intro k
  obtain ⟨v,s⟩ := (sum_laws p).reversible.onto y o
  obtain ⟨_,_,g,_⟩ := form_value p true x v
  exact ⟨v,(point_shift p _ _ _).mpr s,(row_factor p a _ _ _).mpr (other_shift p s k g ▸ g)⟩

theorem shear_measure (x y q t : X) :
    ShearMeasure Q e f o x y q t ↔ RowMeasure Q e f o x y q t :=
  shear_balance p a c (row_factor p a) x y q t

theorem shear_opposite (x y q t : X) :
    ShearOpposite Q e f o x y q t ↔ OppositeMeasure Q e f o x y q t :=
  shear_balance p a c (shear_other_factor p a) x y q t

theorem shear_quadrance : Agree (ShearQuadrance Q e f o) (RowQuadrance Q e f o) :=
  fun x y q => exists_congr fun t => shear_measure p a c x y q t

theorem shear_spread : Agree (ShearSpread Q e f o) (RowSpread Q e f o) :=
  fun x y t => exists_congr fun q => shear_measure p a c x y q t

theorem shear_graph : ShearGraph Q e f o A ↔ RowGraph Q e f o A := by
  have k := shear_quadrance p a c
  have l := shear_spread p a c
  exact ⟨fun g => g.imp (fun v x y z => (v x y z).trans (k x y z))
    (fun v x y z => (v x y z).trans (l x y z)),
    fun g => g.imp (fun v x y z => (v x y z).trans (k x y z).symm)
    (fun v x y z => (v x y z).trans (l x y z).symm)⟩

#print axioms ShearRectangle
#print axioms ShearBalance
#print axioms ShearMeasure
#print axioms ShearOpposite
#print axioms ShearQuadrance
#print axioms ShearSpread
#print axioms ShearGraph
#print axioms shear_rectangle
#print axioms shear_metric
#print axioms shear_balance
#print axioms shear_other_factor
#print axioms shear_measure
#print axioms shear_opposite
#print axioms shear_quadrance
#print axioms shear_spread
#print axioms shear_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
