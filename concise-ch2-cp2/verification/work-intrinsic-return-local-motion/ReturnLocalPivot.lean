import ReturnLocalBase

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

theorem lm_support_of (_p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (s : pj_support Q e) :
    lm_support Q e := by
  obtain ⟨M,N,m,fe,keep,b,u,_,_,bu,diff⟩ := s
  exact ⟨M,N,(pair M N).mpr m,fe,⟨b,u,bu,diff⟩,keep⟩

/-- A motion fixing the reference direction already has its invariant
    direction. For this dichotomy only alignment with e has to be decided. -/
theorem lm_mobile_iff (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) : lm_mobile Q e ↔ pj_one Q := by
  constructor
  · intro mobile M N m
    obtain ⟨u,eu⟩ := m.1.1 e
    rcases pj_decide p p.unit u with eu'|away
    · exact ⟨e,u,p.unit,eu,eu'⟩
    exact mobile M N ((pair M N).mpr m) (fun fe => away (pj_carry m eu fe))
  exact fun one M N m _ => one M N ((pair M N).mp m)

/-- The unrestricted upper bound at the two fixed directions e and x
    gives the test restricted to the stabilizer of e. -/
theorem lm_pivot_of_bound (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (h : pj_bound Q) : lm_bound Q e := by
  intro M N g fe move x y fx fy ex ey
  obtain ⟨w,u,wu,away⟩ := move
  have m := (pair M N).mp g
  have nx : ¬ Origin Q x := fun ox => ex ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  rcases h M N m e x p.unit nx ex fe fx y fy with a|a|all
  · exact (ey a).elim
  · exact a
  exact (away (pj_carry m wu (all w))).elim

/-- Two fixed directions distinct from each other and the reference
    prevent movement at every live test point. -/
theorem lm_pivot_three (p : Spine Q e f o) (h : lm_bound Q e)
    (g : lm_pair Q M N) (ex : ¬ Aligned Q e x) (ey : ¬ Aligned Q e y)
    (xy : ¬ Aligned Q x y) (fe : pj_fixes Q M e) (fx : pj_fixes Q M x)
    (fy : pj_fixes Q M y) (w : X) (nw : ¬ Origin Q w) : pj_fixes Q M w := by
  obtain ⟨u,wu⟩ := g.1.1 w
  rcases pj_decide p nw u with al|away
  · exact ⟨u,wu,al⟩
  exact (xy (h M N g fe ⟨w,u,wu,away⟩ x y fx fy ex ey)).elim

/-- Right multiplication fixes the reference direction and the
    directions of the second axis and the mixed column. -/
theorem lm_pivot_right (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (h : lm_bound Q e)
    (ra : Radial Q e a) (na : ¬ Origin Q a) : ∀ w, ¬ Origin Q w → pj_fixes Q (RightScale Q e f a) w := by
  obtain ⟨_,m⟩ := pj_right_pair p ra na
  obtain ⟨z,gz⟩ := p.incidence.make p.moves (.inl rfl) (.inl rfl)
  have gf := p.incidence.mark p.origin
  refine lm_pivot_three (x:=f) (y:=z) p h ((pair _ _).mpr m) ?_ ?_ ?_ ?_ ?_ ?_
  · intro ef
    exact p.upright ((p.silent ((p.aligned_axis f).mp ef) p.high).symm ▸ p.origin)
  · intro ez
    have rz := (p.aligned_axis z).mp ez
    have eq := (p.incidence.coords p.moves gz (p.row_zero rz) (fun _ => Iff.rfl)).2
    exact p.unit (eq.symm ▸ p.origin)
  · intro fz
    exact p.live (fun t rt => (((p.vertical z).mpr fz) t rt).trans (gz.2.2.1 t rt).symm)
  · exact ⟨a,RightScale.axis p (p.unit_left ra),(p.aligned_axis a).mpr ra⟩
  · obtain ⟨u,gu⟩ := p.incidence.make p.moves (zero_axis p.origin) ra
    exact ⟨u,⟨_,_,_,_,gf,p.times_zero_left ra,p.unit_left ra,gu⟩,
      dr_align p gf gu (p.times_zero_right ra) (p.unit_right ra)⟩
  · obtain ⟨u,gu⟩ := p.incidence.make p.moves ra ra
    exact ⟨u,⟨_,_,_,_,gz,p.unit_left ra,p.unit_left ra,gu⟩,
      dr_align p gz gu (p.unit_right ra) (p.unit_right ra)⟩

/-- On (1,b), a fixed direction identifies the right action (a,ba)
    with the left dilation (a,ab). This compares the two orders. -/
theorem lm_pivot_commutative (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) (h : lm_bound Q e) : Abelian Q e f := by
  intro a b c ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  obtain ⟨x,gx⟩ := p.incidence.make p.moves (.inl rfl) rb
  obtain ⟨u,⟨_,_,_,_,gx',ea,ba,gu⟩,t,rt,tu⟩ := lm_pivot_right p pair h ra na x (pj_right_live p gx)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gx' (fun _ => Iff.rfl)
  obtain rfl := p.incidence.rays.single ea (p.unit_left ra)
  obtain ⟨k,sc⟩ := radial_scale p (pj_right_live p gx) rt
  obtain ⟨_,_,ke,kb,gt⟩ := scaled_axes p gx sc
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gt gu tu
  obtain rfl := p.incidence.rays.single ke (p.unit_right sc.1)
  exact p.incidence.rays.single kb ab ▸ ba

/-- Commutativity recovers the full upper bound at all pivots. -/
theorem lm_bound_iff (p : Spine Q e f o)
    (pair : ∀ A B, lm_pair Q A B ↔ pj_pair Q A B) : lm_bound Q e ↔ pj_bound Q :=
  ⟨fun h => (pj_bound_iff p).mpr (lm_pivot_commutative p pair h),lm_pivot_of_bound p pair⟩

#print axioms lm_support_of
#print axioms lm_mobile_iff
#print axioms lm_pivot_of_bound
#print axioms lm_pivot_three
#print axioms lm_pivot_right
#print axioms lm_pivot_commutative
#print axioms lm_bound_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
