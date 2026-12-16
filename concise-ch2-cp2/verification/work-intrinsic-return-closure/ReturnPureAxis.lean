import ReturnCorDatum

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
/-- Right multiplication is a projective scaling on a commutative chart. -/
theorem pure_axis_scale (s : Start Q e f o) (i : RightScale Q e f a x y) :
    ProjectiveScale Q e a x y := by
  obtain ⟨_,_,_,_,g,u,v,t⟩ := i
  have p := s.1.spine
  exact (p.incidence.projective_scale p.moves _ _ _).mpr
    ⟨(product_axes u).2,_,_,_,_,g,cx_ab s u,cx_ab s v,t⟩

theorem pure_axis_carry (p : Spine Q e f o) (i : ProjectiveScale Q e a x y)
    (l : Aligned Q k x) : Aligned Q k y := by
  rcases point_origin_split p k with z|n
  · exact ⟨y,.inr (fun ⟨t,v,_⟩ => z t v),fun _ => Iff.rfl⟩
  obtain ⟨_,u⟩ := along_scale p n l
  obtain ⟨_,v⟩ := p.product i.1 u.1
  exact pj_direction (pj_compose p u i v)

/-- Surjectivity rules out a zero multiplier since the unit has a preimage. -/
theorem pure_axis_line (s : Start Q e f o) (cover : Covers (RightScale Q e f a)) :
    LineMotion Q (RightScale Q e f a) := by
  obtain ⟨_,i⟩ := cover.2 e
  have p := s.1.spine
  have n : ¬ Origin Q a := fun z => p.unit ((pj_zero p z (pure_axis_scale s i)).symm ▸ p.origin)
  refine ⟨cover.1,cover.2,?_⟩
  intro x y h k
  have u := pure_axis_scale s h
  obtain ⟨_,_,_,v⟩ := undo_scale p u n
  exact ⟨pure_axis_carry p u,pure_axis_carry p v⟩

theorem pure_axis_pair (s : Start Q e f o) (ra : Radial Q e a) (na : ¬ Origin Q a) :
    ∃ b, sc_pair Q (RightScale Q e f a) (RightScale Q e f b) := by
  obtain ⟨b,u,v,w⟩ := pj_right_pair s.1.spine ra na
  refine ⟨b,pure_axis_line s u,pure_axis_line s v,?_⟩
  intro x y i j xi yj
  exact (identity_probe _ _).symm.trans
    ((w xi yj Eq (identity_dilation Q)).trans (identity_probe _ _))

theorem pure_axis (s : Start Q e f o) : pj_axis Q e o := by
  intro a ra
  have p := s.1.spine
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨_,u⟩ := pure_axis_pair s ra n
  exact .inr ⟨⟨_,_,u,RightScale.axis p (p.unit_left ra)⟩,
    fun b l => p.axis ra (fun t => (l t).symm)⟩

theorem pure_axis_outside (s : Start Q e f o) : ¬ ∀ y, Aligned Q e y := by
  have p := s.1.spine
  intro all
  exact p.upright ((p.silent ((p.aligned_axis f).mp (all f)) p.high).symm ▸ p.origin)

theorem pure_axis_reflect (s : Start Q e f o) (m : pmv_pair Q M N) : sc_pair Q M N :=
  pmv_reflect (fun _ _ => s.1.spine.symmetric)
    (still_weak_axis (pure_axis s)) (pure_axis_outside s) m

/-- The two successive applications in the input's axial test are exactly
    the reason for taking a square root in the recovered chart. -/
theorem pure_sgl_axis (s : Start Q e f o) (roots : cor_roots Q e f) :
    sgl_axis Q e o := by
  have p := s.1.spine
  obtain ⟨_,k,_,_,_,ke⟩ := s.from_contact
  have ek := p.symmetric ke
  intro a ra
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨r,rr⟩ := roots a ra
  have ri := (product_axes rr).1
  obtain ⟨b,g⟩ := pure_axis_pair s ri (Temperature.live_right p rr n)
  have er := RightScale.axis p (p.unit_left ri)
  have rsa := RightScale.axis p rr
  obtain ⟨x,kx⟩ := g.2.1.1 k
  obtain ⟨y,xy⟩ := g.2.1.1 x
  have rx := (g.2.2 er kx).mp ek
  have ay := (g.2.2 rsa xy).mp rx
  refine .inr ⟨_,_,x,y,pmv_of g,⟨r,er,rx⟩,xy,?_⟩
  intro z ez zy
  have rz := (g.1.2.2 er z).mp (total_aligned_flip ez)
  have az := total_aligned_flip ((g.1.2.2 rsa z).mp rz)
  exact (radial_row_pin p ra (ge_touch az ay zy)).symm

theorem pure_axis_iff (s : Start Q e f o) : sgl_axis Q e o ↔ cor_roots Q e f := by
  refine ⟨?_,pure_sgl_axis s⟩
  intro h a ra
  have p := s.1.spine
  rcases h a ra with eq|⟨H,J,x,y,m,hit,xy,pin⟩
  · subst a
    exact ⟨o,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨r,er,rr⟩ := (sgl_witness m hit xy pin).1
  have g := pure_axis_reflect s m
  exact ⟨r,sc_product p g er ((p.aligned_axis r).mp (g.1.aligned er)) rr⟩

/-- A nonzero pairing supplies an incident label on the radial pencil.
    Use the captured opposite of the unit as the common contact level. -/
theorem pure_step_hit (s : Start Q e f o)
    (h : Projective.pairing Q e x k a) (na : ¬ Origin Q a) :
    ∃ t, Radial Q k t ∧ Q x t := by
  have p := s.1.spine
  obtain ⟨_,c,_,rc,_,ce⟩ := s.from_contact
  obtain ⟨i,ri,m,_⟩ := p.divide_right h.1 na rc
  obtain ⟨j,ij⟩ := adjoint_exists p ri
  have aj := (pair_hit p (line_pair p h.1 (ij.reverse p) (cx_ab s m))).mpr (p.symmetric ce)
  obtain ⟨_,_,_,w,d,ej,kw,_⟩ := scale_full p ij.1 k
  exact ⟨w,d.ray kw,(h.2 j w ⟨ij.1,_,w,d,ej,kw,fun _ => Iff.rfl⟩).mp aj⟩

theorem pure_test (s : Start Q e f o) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x := by
  have p := s.1.spine
  obtain ⟨_,_,j,_⟩ := pair_value p x e
  rcases p.split j.1 with z|n
  · exact .inr ((Reproduction.silent_iff p p.unit).mpr (p.pin z ▸ j))
  exact .inl (pure_step_hit s j n)

/-- At the displacement into the blank row, every paired motion sends
    the two endpoints to an opposite pair. Their diagonal tests agree. -/
theorem pure_step_opposite (s : Start Q e f o)
    (neg : Plus Q e f e a o) : ent_same Q e e a a := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have reachable : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
    intro a ra
    rcases pure_axis s a ra with z|⟨⟨_,_,m,u⟩,_⟩
    · exact .inl z
    exact .inr ⟨_,_,pmv_of m,u⟩
  have outside := ge_off sym p.upright
    (show sx_quiet Q e f from fun t r h => p.origin t ((p.high t r).mpr h))
  have en := (p.incidence.projective_plus p.moves _ _ _).mpr neg
  intro H J m
  have h := pmv_reflect sym reachable outside m
  have step {b c} (eb : H e b) (ac : H a c) : Q b e ↔ Q c a := by
    have ba := sc_product p h eb en.2.1 ac
    have rb := (product_axes ba).1
    have bc := p.left_dist neg (p.unit_right rb) ba (p.times_zero_right rb)
    exact (negate_bridge p).edge ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.2.2 en.2.2.2
  constructor
  · rintro ⟨b,eb,be⟩
    obtain ⟨_,ac⟩ := h.1.1 a
    exact ⟨_,ac,(step eb ac).mp be⟩
  rintro ⟨c,ac,ca⟩
  obtain ⟨_,eb⟩ := h.1.1 e
  exact ⟨_,eb,(step eb ac).mpr ca⟩

/-- The first coordinate of the shifted point either admits a radial
    contact or vanishes. In the latter case its second coordinate
    separates the transverse case from the blank-row displacement. -/
theorem pure_step (s : Start Q e f o) :
    sgl_step Q e f (IntrinsicSum Q e) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨ee,ef⟩ := slot_axes p (p.incidence.axis p.origin re)
  intro x u xu
  obtain ⟨a,b,w⟩ := p.cover x
  obtain ⟨xe,xf⟩ := slot_axes p w
  obtain ⟨c,add⟩ := g.sum_exists p.origin re w.1
  rcases p.split add.1 with z|n
  · obtain rfl := p.pin z
    have ae := (anchor_edge p.incidence p.moves s.from_contact w.1).mpr ⟨_,p.origin,add⟩
    refine .inr ⟨(pair_hit p xe).mpr ae,?_⟩
    rcases p.split w.2.1 with h|m
    · obtain rfl := p.pin h
      obtain rfl := p.axis w.1 (p.labels w (p.row_zero w.1))
      exact .inl ⟨w.1,pure_step_opposite s add⟩
    have uf := add_first p xu ef xf (g.commute p.origin (g.plus_zero w.2.1 p.origin))
    obtain ⟨t,rt,ut⟩ := pure_step_hit s uf m
    obtain ⟨_,_,br,xy,ry⟩ := p.orbits.transitive x
    exact .inr ⟨t,_,_,rt,ut,br,xy,ry⟩
  exact .inl (pure_step_hit s (add_first p xu ee xe add) n)

#print axioms pure_axis_scale
#print axioms pure_axis_carry
#print axioms pure_axis_line
#print axioms pure_axis_pair
#print axioms pure_axis
#print axioms pure_axis_outside
#print axioms pure_axis_reflect
#print axioms pure_sgl_axis
#print axioms pure_axis_iff
#print axioms pure_step_hit
#print axioms pure_test
#print axioms pure_step_opposite
#print axioms pure_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
