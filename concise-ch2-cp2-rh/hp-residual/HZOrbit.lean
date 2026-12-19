import HZCut

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ρ : α → X}
variable {N U V W B C E Y Z T L A₀ A₁ X₀ X₁ : (X × (α → X)) × (X × (α → X))}
variable {A A' B' : X × (α → X)}
variable {S : X → Prop} {G : (X → X → Prop) → X → Prop}

/-- Projecting each successive observation gives an orbit of the
    projected seed. Existence uses only totality of the original action. -/
theorem hz_orbit (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (cut : HZCut Q e o F R N S N T) (path : HMOrbit Q e o F R N Y) :
    ∃ Z, HMOrbit Q e o F R T Z ∧ HZCut Q e o F R N S Y Z := by
  refine path (fun Y => ∃ Z, HMOrbit Q e o F R T Z ∧ HZCut Q e o F R N S Y Z)
    ⟨T,fun _ start _ => start,cut⟩ ?_
  rintro U V ⟨B,old,prev⟩ uv
  obtain ⟨C,bc⟩ := total B prev.2.1
  exact ⟨C,hm_step old bc,hz_next w idx total prev uv bc⟩

/-- Every old comparison holds throughout the smaller orbit. Testing
    each selected state against that orbit forces perpendicularity. -/
theorem hz_inside (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (seed : HOSpace Q e o F R N)
    (base : HMCore Q e o F R N T) (quiet : HZQuiet Q e o F R N S T)
    (core : HMCore Q e o F R T Y) :
    HMCore Q e o F R N Y ∧ HZQuiet Q e o F R N S Y := by
  have reach : ∀ Z, HMOrbit Q e o F R T Z →
      HMCore Q e o F R N Z ∧ HZQuiet Q e o F R N S Z := by
    intro Z orbit
    exact orbit (fun Z => HMCore Q e o F R N Z ∧ HZQuiet Q e o F R N S Z)
      ⟨base,quiet⟩ (fun _ _ p step =>
        ⟨hm_stable w idx total seed p.1 step,hz_stable w idx p.2 step⟩)
  refine ⟨⟨core.1,?_⟩,?_⟩
  · intro a U V ru rv tests
    exact core.2 a U V ru rv (fun Z orbit => (reach Z orbit).1.2 a U V ru rv tests)
  intro h sh U V ev x yu
  have ru := ev.1.1.1
  obtain ⟨_,uy⟩ := ht_pair_total w idx (ho_valid ru) (ho_valid core.1)
  have test : ∀ Z, HMOrbit Q e o F R T Z → HMRead Q e o F o U U Z := by
    intro Z orbit a b _ uz
    obtain ⟨_,zu⟩ := ht_pair_total w idx (ho_valid (reach Z orbit).1.1) (ho_valid ru)
    have bo := (aq_star_zero w (ht_pair_star w idx zu uz)).mpr
      ((reach Z orbit).2 h sh U V ev _ zu)
    exact am_move w am_zero_left am_refl am_refl (am_rev bo)
  exact (aq_star_zero w (ht_pair_star w idx uy yu)).mpr
    ((am_zero w (core.2 o U U ru ru test _ _ uy uy)).mpr (.inl am_refl))

/-- The reverse direction uses the projected observers, which need
    not belong to either of the two families. -/
theorem hz_generate (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) (cut : HZCut Q e o F R N S N T)
    (existsCut : ∀ U, HOSpace Q e o F R U → ∃ B, HZCut Q e o F R N S U B)
    (core : HMCore Q e o F R N Y) (quiet : HZQuiet Q e o F R N S Y) :
    HMCore Q e o F R T Y := by
  apply (hm_determined w idx cut.2.1).mpr
  refine ⟨core.1,?_⟩
  intro U V ru rv tests x y uy vy
  obtain ⟨B,one⟩ := existsCut U ru
  obtain ⟨C,two⟩ := existsCut V rv
  have equal : ∀ Z, HMOrbit Q e o F R N Z → HMSame Q e o F B C Z := by
    intro Z path a b bz cz
    obtain ⟨L,orbit,other⟩ := hz_orbit w idx total cut path
    have rl := ho_valid other.2.1
    obtain ⟨_,ul⟩ := ht_pair_total w idx (ho_valid ru) rl
    obtain ⟨_,vl⟩ := ht_pair_total w idx (ho_valid rv) rl
    exact am_trans (hz_adjoint w idx one other bz ul)
      (am_trans (tests L orbit _ _ ul vl) (am_rev (hz_adjoint w idx two other cz vl)))
  obtain ⟨_,by'⟩ := ht_pair_total w idx (ho_valid one.2.1) (ho_valid core.1)
  obtain ⟨_,cy⟩ := ht_pair_total w idx (ho_valid two.2.1) (ho_valid core.1)
  have bc := ((hm_determined w idx cut.1).mp core).2 B C one.2.1 two.2.1 equal _ _ by' cy
  exact am_trans (am_rev (one.2.2.2 Y core.1 quiet _ _ by' uy))
    (am_trans bc (two.2.2.2 Y core.1 quiet _ _ cy vy))

#print axioms hz_orbit
#print axioms hz_inside
#print axioms hz_generate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
