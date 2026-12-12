import NativeReplayOutputLanguage

/-! On a polar chord both projective denominators are opposite.
The ratio of the two ordinary finite triangle areas is therefore
forced. Its third power law is a conclusion of the calculation. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Times Radial)
open NativeCompletedScalarAlgebra
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)

def mate (t : Scalar) := -2-t

noncomputable def secantValue (sign : Bool) (t : Scalar) :=
  if sign then (1+t)^3 else ((1+t)^3)⁻¹

theorem polar_chord_iff (t : Scalar) (p : X) :
    PolarChord Q C.E C.F (C.axisPoint t) p ↔ p=C.axisPoint (mate t) := by
  constructor
  · rintro ⟨hp,m,u,hm,hi,hu,hc⟩
    obtain ⟨r,rfl⟩ := (C.axis _).mp hp
    obtain ⟨a,rfl⟩ := (C.axis _).mp hm
    have he := (C.incident a 0 1 0).mp hi
    rw [star_one,star_zero] at he
    have h := (C.axis_eq _ _).mp (((C.plus _ _ _).mp hc).symm.trans ((C.plus _ _ _).mp hu))
    apply (C.axis_eq _ _).mpr
    unfold mate
    grind only
  · rintro rfl
    refine ⟨C.on_axis _,C.axisPoint (-1),_,C.on_axis _,(C.incident (-1) 0 1 0).mpr ?_,
      (C.plus _ _ _).mpr rfl,(C.plus _ _ _).mpr ((C.axis_eq _ _).mpr ?_)⟩
    · rw [star_one,star_zero]
      grind only
    · unfold mate
      grind only

theorem chord_collapses (t : Scalar) :
    PolarChord Q C.E C.F (C.axisPoint t) (C.axisPoint t) ↔ Q (C.axisPoint t) C.E := by
  rw [polar_chord_iff,C.axis_eq]
  change t=mate t ↔ Q (C.xy t 0) (C.xy 1 0)
  rw [C.incident,star_one,star_zero]
  unfold mate
  constructor <;> intro h <;> grind only

theorem project_edge_iff (t : Scalar) (u h : X) :
    ProjectEdge Q C.E C.F (C.axisPoint t) u h ↔
      1+t≠0 ∧ u=C.axisPoint (t*(1+t)⁻¹) ∧ h=C.axisPoint ((1+t)⁻¹) := by
  constructor
  · rintro ⟨b,hb,hh,hu⟩
    obtain rfl := (C.plus 1 t _).mp hb
    obtain ⟨hn,rfl⟩ := (C.inverse _ _).mp hh
    exact ⟨hn,(C.times _ _ _).mp hu,rfl⟩
  · rintro ⟨hn,rfl,rfl⟩
    exact ⟨_,(C.plus 1 t _).mpr rfl,(C.inverse _ _).mpr ⟨hn,rfl⟩,(C.times _ _ _).mpr rfl⟩

theorem project_edge_domain {x : X} (hx : Radial Q C.E x) :
    (∃ u h, ProjectEdge Q C.E C.F x u h) ↔ ¬ Q x C.E := by
  obtain ⟨t,rfl⟩ := (C.axis _).mp hx
  have he : Q (C.axisPoint t) C.E ↔ 1+t=0 := by
    rw [ChartMap.axisPoint,ChartMap.E,C.incident,star_one,star_zero]
    constructor <;> intro h <;> grind only
  rw [he]
  constructor
  · rintro ⟨u,h,hp⟩
    exact ((project_edge_iff C _ _ _).mp hp).1
  · exact fun hn => ⟨_,_,(project_edge_iff C _ _ _).mpr ⟨hn,rfl,rfl⟩⟩

private theorem ratio (a b : Scalar) (ha : a≠0) (z : X) :
    Times Q C.E C.F (C.axisPoint a) z (C.axisPoint (a*b)) ↔ z=C.axisPoint b := by
  constructor
  · intro hz
    obtain ⟨c,rfl⟩ := (C.axis z).mp hz.choose_spec.choose_spec.2.1.2.1
    have he := (C.axis_eq _ _).mp ((C.times _ _ _).mp hz)
    exact (C.axis_eq _ _).mpr
      (((mul_eq_zero_iff a (c-b)).mp (by grind only)).resolve_left ha |> fun h => by grind only)
  · rintro rfl
    exact (C.times _ _ _).mpr rfl

private theorem triangle_ratio (sign : Bool) (t : Scalar) (ht : 1+t≠0) (z : X) :
    let d := mate t-t
    let a := (mate t*(1+mate t)⁻¹-t*(1+t)⁻¹)*(1+mate t)⁻¹
    (if sign then Times Q C.E C.F (C.axisPoint a) z (C.axisPoint d)
      else Times Q C.E C.F (C.axisPoint d) z (C.axisPoint a)) ↔
    z=C.axisPoint (secantValue sign t) := by
  intro d a
  have hd : d≠0 := by unfold d mate; grind only
  have hm : 1+mate t≠0 := by unfold mate; grind only
  have hi : (1+t)*(1+t)⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel _ ht
  have hj : (1+mate t)*(1+mate t)⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel _ hm
  have h₁ : (1+mate t)⁻¹= -(1+t)⁻¹ := by
    unfold mate at hj ⊢
    grind only
  have h₂ : a*(1+t)^3=d := by
    unfold a d
    rw [h₁]
    unfold mate
    grind only
  have ha : a≠0 := fun hx => hd (by rw [← h₂,hx]; grind only)
  cases sign with
  | true =>
    change Times _ _ _ _ _ _ ↔ z=C.axisPoint ((1+t)^3)
    rw [← h₂]
    exact ratio C a _ ha z
  | false =>
    have hn : (1+t)^3≠0 := fun hx => hd (by rw [← h₂,hx]; grind only)
    have hi' : (1+t)^3*((1+t)^3)⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel _ hn
    have ht' : d*((1+t)^3)⁻¹=a := by rw [← h₂]; grind only
    change Times _ _ _ _ _ _ ↔ z=C.axisPoint (((1+t)^3)⁻¹)
    rw [← ht']
    exact ratio C d _ hd z

theorem secant_triangle_iff (sign : Bool) (t : Scalar) (ht : 1+t≠0) (z : X) :
    SecantTriangle Q C.E C.F sign (C.axisPoint t) (C.axisPoint (mate t)) z ↔
      z=C.axisPoint (secantValue sign t) := by
  have hratio := triangle_ratio C sign t ht z
  dsimp only at hratio
  rw [← hratio]
  constructor
  · rintro ⟨u,h,v,j,w,d,a,hu,hv,hw,hd,ha,hz⟩
    obtain ⟨_,rfl,rfl⟩ := (project_edge_iff C _ _ _).mp hu
    obtain ⟨_,rfl,rfl⟩ := (project_edge_iff C _ _ _).mp hv
    obtain rfl := (C.difference _ _ _).mp hw
    obtain rfl := (C.difference _ _ _).mp hd
    obtain rfl := (C.times _ _ _).mp ha
    exact hz
  · intro hz
    have hm : 1+mate t≠0 := by unfold mate; grind only
    exact ⟨_,_,_,_,_,_,_,(project_edge_iff C _ _ _).mpr ⟨ht,rfl,rfl⟩,
      (project_edge_iff C _ _ _).mpr ⟨hm,rfl,rfl⟩,(C.difference _ _ _).mpr rfl,
      (C.difference _ _ _).mpr rfl,(C.times _ _ _).mpr rfl,hz⟩

#print axioms polar_chord_iff
#print axioms chord_collapses
#print axioms project_edge_domain
#print axioms secant_triangle_iff
end Concise.NativeIncidenceDiagram
