import ReturnComplexEval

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem cs_eval_sum (s : Start Q e f o)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y)
    (ax : sd_eq U (mc_point Q e f x)) (by' : sd_eq V (mc_point Q e f y))
    (xy : Plus Q e f x y z) : sd_eq (mc_sum Q e f U V) (mc_point Q e f z) :=
  sd_trans (sd_add ax by') (fun _ => mc_sum_point s fx fy xy)

theorem cs_eval_minus (s : Start Q e f o) (fx : Adjoint Q e f x x)
    (ax : sd_eq U (mc_point Q e f x)) (xy : Plus Q e f x y o) :
    sd_eq (mc_neg Q e f o U) (mc_point Q e f y) :=
  sd_trans (sd_neg_congr ax) (sd_neg_point s fx xy)

theorem cs_eval_add_value (s : Start Q e f o)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) (xy : Plus Q e f x y z) :
    cs_eval Q e f i z (cs_add Q e f α β) := by
  obtain ⟨_,_,g,ra,ib⟩ := xa
  obtain ⟨_,_,j,rc,id'⟩ := yb
  obtain ⟨u,v,⟨ac,bd⟩,t⟩ := (g.plus_iff s.1.spine j).mp xy
  exact ⟨u,v,t,cs_eval_sum s g.realPart j.realPart ra rc ac,
    cs_eval_sum s g.imagPart j.imagPart ib id' bd⟩

theorem cs_eval_add (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) (zc : cs_eval Q e f i z γ) :
    Plus Q e f x y z ↔ cs_eq (cs_add Q e f α β) γ := by
  refine ⟨fun xy => cs_eval_unique s ph (cs_eval_add_value s xa yb xy) zc,?_⟩
  intro eq
  have p := s.1.spine
  obtain ⟨_,xy⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (cs_eval_radial s xa) (cs_eval_radial s yb)
  exact cs_eval_inj s (cs_eval_congr (cs_eval_add_value s xa yb xy) eq) zc ▸ xy

theorem cs_eval_neg_value (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (xy : Plus Q e f x y o) :
    cs_eval Q e f i y (cs_neg Q e f o α) := by
  have p := s.1.spine
  obtain ⟨a,b,g,ra,ib⟩ := xa
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr xy).2.1
  obtain ⟨c,d,j⟩ := cartesian_exists p (cx_ab s) ph ry
  have zero := cx_embed p (cx_live p ph).1 (adjoint_zero p)
  obtain ⟨ac,bd⟩ := (cx_add p (cx_ab s) ph g j zero).mp xy
  exact ⟨c,d,j,cs_eval_minus s g.realPart ra ac,cs_eval_minus s g.imagPart ib bd⟩

theorem cs_eval_neg (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) :
    Plus Q e f x y o ↔ cs_eq (cs_neg Q e f o α) β := by
  refine ⟨fun xy => cs_eval_unique s ph (cs_eval_neg_value s ph xa xy) yb,?_⟩
  intro eq
  have p := s.1.spine
  obtain ⟨_,xy⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (cs_eval_radial s xa) (zero_axis p.origin)
  exact cs_eval_inj s (cs_eval_congr (cs_eval_neg_value s ph xa xy) eq) yb ▸ xy

/-- The trace fixes the real coordinate and puts the imaginary
    coordinates of the original scalar and its adjoint in opposition. -/
theorem cs_eval_conj_value (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (xy : Adjoint Q e f x y) :
    cs_eval Q e f i y (cs_conj Q e f o α) := by
  have p := s.1.spine
  obtain ⟨a,b,g,ra,ib⟩ := xa
  obtain ⟨c,d,j⟩ := cartesian_exists p (cx_ab s) ph xy.1
  obtain ⟨z,aa,t⟩ := (cx_trace p (cx_ab s) ph g).mp xy
  have real := cx_embed p (cx_live p ph).1 (g.realPart.add p g.realPart aa aa)
  obtain ⟨ac,bd⟩ := (cx_add p (cx_ab s) ph g j real).mp t
  obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin aa ac
  exact ⟨_,d,j,ra,cs_eval_minus s g.imagPart ib bd⟩

theorem cs_eval_conj (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β) :
    Adjoint Q e f x y ↔ cs_eq (cs_conj Q e f o α) β := by
  refine ⟨fun xy => cs_eval_unique s ph (cs_eval_conj_value s ph xa xy) yb,?_⟩
  intro eq
  obtain ⟨_,xy⟩ := adjoint_exists s.1.spine (cs_eval_radial s xa)
  exact cs_eval_inj s (cs_eval_congr (cs_eval_conj_value s ph xa xy) eq) yb ▸ xy

theorem cs_eval_product (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y)
    (ax : sd_eq U (mc_point Q e f x)) (by' : sd_eq V (mc_point Q e f y))
    (xy : Times Q e f x y z) : sd_eq (sd_mul Q e f o U V) (mc_point Q e f z) :=
  sd_trans (sd_symm (sd_congr h s nh (mc_principal s fx) (mc_principal s fy)
    (sd_symm ax) (sd_symm by'))) (sd_point h s nh fx fy xy)

theorem cs_eval_mul_value (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β)
    (xy : Times Q e f x y z) : cs_eval Q e f i z (cs_mul Q e f o α β) := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  obtain ⟨a,b,g,ra,ib⟩ := xa
  obtain ⟨c,d,j,rc,id'⟩ := yb
  obtain ⟨u,v,t⟩ := cartesian_exists p ab ph (product_axis xy)
  obtain ⟨_,_,_,_,ac,bd,ad,bc,sub,sum⟩ := (cx_mul p ab ph g j t).mp xy
  have fac := g.realPart.product p j.realPart ac (ab ac)
  have fbd := g.imagPart.product p j.imagPart bd (ab bd)
  have fad := g.realPart.product p j.imagPart ad (ab ad)
  have fbc := g.imagPart.product p j.realPart bc (ab bc)
  obtain ⟨_,fn',neg⟩ := cx_mirror p fbd
  have diff := undo_sum p ((Seed.moves p.incidence p.moves).commute p.origin sub) neg
  exact ⟨u,v,t,cs_eval_sum s fac fn'
    (cs_eval_product h s nh g.realPart j.realPart ra rc ac)
    (cs_eval_minus s fbd (cs_eval_product h s nh g.imagPart j.imagPart ib id' bd) neg) diff,
    cs_eval_sum s fad fbc (cs_eval_product h s nh g.realPart j.imagPart ra id' ad)
    (cs_eval_product h s nh g.imagPart j.realPart ib rc bc) sum⟩

theorem cs_eval_mul (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f)
    (ph : AxialPhase Q e f o i) (xa : cs_eval Q e f i x α) (yb : cs_eval Q e f i y β)
    (zc : cs_eval Q e f i z γ) :
    Times Q e f x y z ↔ cs_eq (cs_mul Q e f o α β) γ := by
  refine ⟨fun xy => cs_eval_unique s ph (cs_eval_mul_value h s nh ph xa yb xy) zc,?_⟩
  intro eq
  obtain ⟨_,xy⟩ := s.1.spine.product (cs_eval_radial s xa) (cs_eval_radial s yb)
  exact cs_eval_inj s (cs_eval_congr (cs_eval_mul_value h s nh ph xa yb xy) eq) zc ▸ xy

#print axioms cs_eval_sum
#print axioms cs_eval_minus
#print axioms cs_eval_add_value
#print axioms cs_eval_add
#print axioms cs_eval_neg_value
#print axioms cs_eval_neg
#print axioms cs_eval_conj_value
#print axioms cs_eval_conj
#print axioms cs_eval_product
#print axioms cs_eval_mul_value
#print axioms cs_eval_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
