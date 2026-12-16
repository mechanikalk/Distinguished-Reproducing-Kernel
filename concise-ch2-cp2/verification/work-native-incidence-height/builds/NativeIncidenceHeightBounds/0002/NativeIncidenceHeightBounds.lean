import NativeIncidenceHeightTests

/-! The unit comparison advances by the same paired motion at every level. Prove the exact early and late cases without assuming that the input is single valued. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {F : (X → Prop) → Prop} {h : X}

theorem OrbitSource.stage_cases (s : OrbitSource K e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h a)
    (cu : Times (Links K) e f a h b) (r : RowReading (Links K) e e e F z) :
    z=e ∨ z=h ∨ z=a ∨ (z=b ∧ ¬ ∃ V, Narrow (Links K) F V) := by
  obtain ⟨j,factor,path⟩ := (s.paired_reading e e F z).mp r
  have p := s.site.2.2
  have mul := axis_product p s.site.1.2.2.1
  have eq := p.incidence.single p.moves ((s.height_unit j).mp factor) two
  subst j
  let Q := Links K
  let initial := fun U : X → Prop => ∀ x, U x
  let levels (G : (X → Prop) → Prop) (u : X) :=
      (G=initial ∧ u=e) ∨ (G=Narrow Q initial ∧ u=h) ∨
      (G=Narrow Q (Narrow Q initial) ∧ u=a) ∨ (u=b ∧ ¬ ∃ V, Narrow Q G V)
  have seen : levels F z := by
    apply path levels (.inl ⟨rfl,rfl⟩)
    rintro G x y (⟨rfl,yx⟩|⟨rfl,yx⟩|⟨rfl,yx⟩|⟨_,stop⟩) n k
    · subst x
      exact .inr (.inl ⟨rfl,p.incidence.rays.single ((mul _ _ _).mp k) (p.unit_left two.1)⟩)
    · subst x
      exact .inr (.inr (.inl ⟨rfl,p.incidence.rays.single ((mul _ _ _).mp k) sq⟩))
    · subst x
      exact .inr (.inr (.inr ⟨p.incidence.rays.single ((mul _ _ _).mp k) cu,no_four_rows (incidence_rectangle p)⟩))
    · exact (stop n).elim
  exact seen.imp And.right (fun r => r.imp And.right (fun w => w.imp And.right id))

theorem height_gap (p : Spine Q e f o) (anc : Anchor Q e)
    (two : Plus Q e f e e h) (sq : Times Q e f h h a) (cu : Times Q e f a h b) :
    b≠e ∧ b≠h ∧ b≠a := by
  have live := no_return p anc (depth_unit p) ((p.incidence.projective_plus p.moves _ _ _).mpr two)
  have u := p.unit_left two.1
  have mh := mark_add p (depth_unit p) (depth_unit p) two
  have na : a≠e := fun g => marked_double_ne_unit p (no_return p anc) two mh (g ▸ sq)
  have ah : a≠h := fun g => adjacent_distinct p two (p.cancel_right live u (g ▸ sq))
  exact ⟨fun g => marked_double_ne_unit p (no_return p anc) two (mark_mul p mh mh sq) (g ▸ cu),
    fun g => na (p.cancel_right live (g ▸ cu) u),fun g => ah (p.cancel_right live (g ▸ cu) sq)⟩

theorem OrbitSource.full_of_fixed (s : OrbitSource K e f o) (eq : Agree K (HeightTable K)) :
    FillsHeight K := by
  intro u z mark k F n r
  have same := (s.unit_only u).mp mark
  subst u
  obtain ⟨h,q,run⟩ := (s.height_at _ _ _).mp ((eq _ _ _).mp k)
  obtain ⟨a,sq,cu⟩ := (s.product_at_height ((s.height_unit _).mp q).1).mp run
  obtain ⟨l,m,j⟩ := height_gap s.site.2.2 s.unsigned.1 ((s.height_unit _).mp q) sq cu
  exact (s.stage_cases ((s.height_unit _).mp q) sq cu r).elim l
    (fun h => h.elim m (fun g => g.elim j (fun b => b.2 n)))

theorem OrbitSource.within_of_fixed (s : OrbitSource K e f o) (eq : Agree K (HeightTable K)) :
    WithinHeight K := by
  intro u z mark k
  have same := (s.unit_only u).mp mark
  subst u
  obtain ⟨i,u,F,r,_⟩ := (eq e e z).mp k
  have ie := (s.unit_only i).mp u
  subst i
  exact ⟨F,r⟩

theorem OrbitSource.joint_height (s : OrbitSource K e f o) :
    Agree K (HeightTable K) ↔ WithinHeight K ∧ FillsHeight K :=
  ⟨fun h => ⟨s.within_of_fixed h,s.full_of_fixed h⟩,fun h => s.height_sufficient h.1 h.2⟩

#print axioms OrbitSource.stage_cases
#print axioms height_gap
#print axioms OrbitSource.full_of_fixed
#print axioms OrbitSource.within_of_fixed
#print axioms OrbitSource.joint_height
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
