import NativeNormParts

/-! Differences of measured ratios form a closed real arithmetic.
    Uniqueness is tested against every graph output, even before the
    real criterion is imposed on that output. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {L : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o : X}

def RealUnique (L : X → X → X → Prop) (R : X → Prop) :=
  ∃ z, DrawReal L z ∧ R z ∧ ∀ w, R w → w=z

def RealTruth (L : X → X → X → Prop) :=
  ∀ x y, DrawTest L x → DrawTest L y →
    ∃ a b, DrawReal L a ∧ DrawReal L b ∧ DrawTest L a ∧ DrawTest L b ∧
      ∀ z, (DrawRead L DrawBoth x y z ↔ z=a) ∧ (DrawRead L DrawEither x y z ↔ z=b)

theorem norm_real_truth (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) : RealTruth L := by
  have p := d.1.geometry.spine
  have zero := (norm_draw_real d v o).mpr (adjoint_zero p)
  have one := (norm_draw_real d v e).mpr (adjoint_unit p)
  have z := (draw_test d v o).mpr (.inl rfl)
  have u := (draw_test d v e).mpr (.inr rfl)
  intro x y hx hy
  rcases (draw_test d v x).mp hx with rfl|rfl <;> rcases (draw_test d v y).mp hy with rfl|rfl
  · exact ⟨_,_,zero,zero,z,z,fun w => (draw_truth d v w).1⟩
  · exact ⟨_,_,zero,one,z,u,fun w => (draw_truth d v w).2.1⟩
  · exact ⟨_,_,zero,one,z,u,fun w => (draw_truth d v w).2.2.1⟩
  · exact ⟨_,_,one,one,u,u,fun w => (draw_truth d v w).2.2.2⟩

def RatioClosure (L : X → X → X → Prop) :=
  (∀ x, DrawReal L x → DrawValues L x) ∧
  (∀ x, TableCentre L x ∨ TableOne L x ∨ DrawMark L x → DrawReal L x) ∧
  (∀ x y, DrawReal L x → DrawReal L y →
    RealUnique L (DrawRead L DrawAdd x y) ∧ RealUnique L (DrawRead L DrawSubtract x y) ∧
      RealUnique L (DrawRead L DrawMultiply x y)) ∧
  (∀ x y, DrawReal L x → DrawMark L y → RealUnique L (DrawRead L DrawIterate x y)) ∧
  (∀ x, DrawReal L x → ¬ TableCentre L x →
    ∃ y, DrawReal L y ∧ ¬ TableCentre L y ∧ DrawReciprocal L x y ∧ DrawReciprocal L y x ∧
      ∀ z, DrawReciprocal L x z ∨ DrawReciprocal L z x → z=y) ∧
  (∀ z y, TableCentre L z → ¬ (DrawReciprocal L z y ∨ DrawReciprocal L y z)) ∧
  (∀ x y u v z, DrawReal L x → DrawReal L y → DrawRead L DrawMultiply x x u →
    DrawRead L DrawMultiply y y v → DrawRead L DrawAdd u v z → TableCentre L z → x=z ∧ y=z) ∧
  RealTruth L

theorem norm_real_unique {R : X → Prop} (out : DrawUnique L R)
    (closed : ∀ z, R z → DrawReal L z) : RealUnique L R := by
  obtain ⟨z,_,rz,unique⟩ := out
  exact ⟨z,closed z rz,rz,unique⟩

theorem norm_closed (d : DualTests Q e f o) (v : PencilMeasure Q e f o L) : RatioClosure L := by
  have h := d.1.geometry
  have p := h.spine
  have c : Abelian Q e f := dilation_order p h.anchor d.2
  have solo := solo_arithmetic h (sight_row_graph d v) c
  have real (x : X) := (norm_draw_real d v x).trans (solo.criterion x).symm
  have m := matches_drawings d v
  have ar := (measured_iff.mpr d).arithmetic
  have add (x y z : X) := (m.add x y z).trans (ar.plus x y z)
  have sub (x y z : X) := (m.sub x y z).trans (ar.minus x y z)
  have mul (x y z : X) := (m.mul x y z).trans (ar.times x y z)
  have inv (x y : X) := (m.inverse x y).trans (ar.inverse x y)
  have draw := (table_drawings d v).2.1
  have det := pencil_detect d v
  have values (x : X) (hx : DrawReal L x) := (m.axis x).mpr ((real x).mp hx).1
  refine ⟨values,?_,?_,?_,?_,?_,?_,norm_real_truth d v⟩
  · rintro x (zero|one|mark)
    · obtain rfl := (det.zero x).mp zero
      exact (real _).mpr solo.zero
    · obtain rfl := (det.unit x).mp one
      exact (real _).mpr solo.one
    apply (real x).mpr
    exact mark (Solo L Q e o) (fun _ hz => (det.zero _).mp hz ▸ solo.zero)
      (fun _ _ _ prev hu step =>
        solo.add prev ((det.unit _).mp hu ▸ solo.one) ((add _ _ _).mp step))
  · intro x y hx hy
    obtain ⟨a,b,k⟩ := draw.1 x y (values x hx) (values y hy)
    have l := (real x).mp hx
    have r := (real y).mp hy
    exact ⟨norm_real_unique a fun z s => (real z).mpr (solo.add l r ((add _ _ _).mp s)),
      norm_real_unique b fun z s => (real z).mpr (solo.subtract l r ((sub _ _ _).mp s)),
      norm_real_unique k fun z s => (real z).mpr (solo.multiply l r ((mul _ _ _).mp s))⟩
  · intro x y hx hy
    apply norm_real_unique (draw.2.1 x y (values x hx) hy)
    intro z step
    apply (real z).mpr
    exact ((m.power x y z).mp step).2 (fun _ a => Solo L Q e o a) (fun _ _ => solo.one)
      (fun _ _ _ _ prev _ prod => solo.multiply prev ((real x).mp hx) ((ar.times _ _ _).mp prod))
  · intro x hx live
    obtain ⟨y,ry,ny,xy,yx,only⟩ := draw.2.2 x (values x hx) live
    obtain ⟨_,ad⟩ := adjoint_exists p ((m.axis y).mp ry)
    have rev := ((norm_draw_real d v x).mp hx).inverse p ad ((inv x y).mp xy)
    have eq := only _ (.inr ((inv _ _).mpr rev))
    exact ⟨y,(norm_draw_real d v y).mpr (eq ▸ ad),ny,xy,yx,only⟩
  · intro z y hz s
    obtain rfl := (det.zero z).mp hz
    exact solo.no_inverse y (s.imp (inv _ _).mp (inv _ _).mp)
  intro x y u w z hx hy xx yy total hz
  obtain rfl := (det.zero z).mp hz
  exact solo.anisotropic ((real x).mp hx) ((real y).mp hy)
    ((mul _ _ _).mp xx) ((mul _ _ _).mp yy) ((add _ _ _).mp total)

#print axioms RealUnique
#print axioms RealTruth
#print axioms norm_real_truth
#print axioms RatioClosure
#print axioms norm_real_unique
#print axioms norm_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
