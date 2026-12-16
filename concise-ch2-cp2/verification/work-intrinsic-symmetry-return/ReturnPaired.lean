import SurvivalSelection

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- Alignment is decidable as a proposition by the recovered spread.
   No equality decision on the entire carrier is used. -/
theorem align_cases (r : ReturnsAt K e f o) (x y : X) :
    Aligned (Links K) x y ∨ ¬ Aligned (Links K) x y := by
  rcases nonzero_input r.spine x with hx|hx
  · exact .inl ⟨y,.inr (fun ⟨u,p,_⟩ => hx u p),fun _ => Iff.rfl⟩
  rcases nonzero_input r.spine y with hy|hy
  · exact .inl ⟨y,.inr (fun ⟨u,_,p⟩ => hy u p),fun _ => Iff.rfl⟩
  have law := r.source.measurements
  obtain ⟨s,t,val⟩ := (law.1 y x).mpr ⟨hy,hx⟩
  have h := (law.2.1 y x s t val).2.1
  exact (nonzero_input r.spine s).imp h.mp (fun no a => no (h.mpr a))

variable {F : X → X → X}

/- A single incidence in the output already supplies a meeting,
   because its label carries a whole constant row. -/
theorem link_hit (r : ReturnsAt K e f o) (h : Links (Redo K e U) x y) :
    ∃ z, Intersects (Links K) e U z := by
  rcases h with ⟨_,_,_,row⟩|⟨_,_,_,row⟩
  · exact redo_hit r (row e) (.inr r.spine.unit)
  · exact redo_hit r (row e) (.inr r.spine.unit)

theorem back_on_hit (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U)
    (hit : ∃ z, Intersects (Links (Entries F)) e U z) :
    Agree (Entries F) (Redo (Entries F) e U) :=
  (Survival.full_iff F r cp read).mpr ((Survival.distinct_iff F r read).mpr hit)

/- On a potential miss, alignment in the output has exactly the
   conditional content below. In particular it is then universal. -/
theorem align_on_hit (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) (k x : X) :
    let K := Entries F
    Aligned (Links (Redo K e U)) k x ↔
      ((∃ z, Intersects (Links K) e U z) → Aligned (Links K) k x) := by
  intro K
  let S := Redo K e U
  have links (hit : ∃ z, Intersects (Links K) e U z) : Equivalent (Links K) (Links S) :=
    fun a b => or_congr ((back_on_hit r cp read hit).edges a b)
      ((back_on_hit r cp read hit).edges b a)
  constructor
  · exact fun h hit => (aligned_change (links hit) k x).mpr h
  intro h
  rcases align_cases r k x with yes|no
  · obtain ⟨y,ry,same⟩ := yes
    refine ⟨y,?_,fun a => ?_⟩
    · rcases ry with eq|disjoint
      · exact .inl eq
      right
      rintro ⟨a,i,j⟩
      have g := links (link_hit r i)
      exact disjoint ⟨a,(g _ _).mpr i,(g _ _).mpr j⟩
    have t (hit) := (links hit y a).symm.trans ((same a).trans (links hit x a))
    exact ⟨fun i => (t (link_hit r i)).mp i,fun i => (t (link_hit r i)).mpr i⟩
  exact ⟨x,.inr (fun ⟨_,i,_⟩ => no (h (link_hit r i))),fun _ => Iff.rfl⟩

#print axioms align_cases
#print axioms link_hit
#print axioms back_on_hit
#print axioms align_on_hit

theorem paired_forward (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U)
    (g : LinkedPair (Entries F) M N) : LinkedPair (Redo (Entries F) e U) M N := by
  let K := Entries F
  let S := Redo K e U
  have motion {D : X → X → Prop} (a : LineMotion (Links K) D) : LineMotion (Links S) D := by
    refine ⟨a.1,a.2.1,?_⟩
    intro x y m k
    exact (align_on_hit r cp read k x).trans
      (Iff.trans ⟨fun h hit => (a.2.2 m k).mp (h hit),fun h hit => (a.2.2 m k).mpr (h hit)⟩
        (align_on_hit r cp read k y).symm)
  refine ⟨motion g.1,motion g.2.1,?_⟩
  intro x y u v mx ny z
  have on_hit (hit : ∃ w, Intersects (Links K) e U w) :=
    (Survival.move_pair (back_on_hit r cp read hit) g).2.2 mx ny z
  have live (l : ¬Origin (Links K) x ∨ ¬Origin (Links K) y) :
      (S x y z ↔ S u v z) ∧ (S y x z ↔ S v u z) := by
    have m : ¬Origin (Links K) u ∨ ¬Origin (Links K) v :=
      l.imp (fun a b => a ((g.zero mx).mpr b)) (fun a b => a ((g.swap.zero ny).mpr b))
    exact ⟨⟨fun a => (on_hit (redo_hit r a l)).1.mp a,
             fun a => (on_hit (redo_hit r a m)).1.mpr a⟩,
           ⟨fun a => (on_hit (redo_hit r a l.symm)).2.mp a,
             fun a => (on_hit (redo_hit r a m.symm)).2.mpr a⟩⟩
  rcases nonzero_input r.spine x with zx|nx
  · rcases nonzero_input r.spine y with zy|ny'
    · have a := (r.spine.pin zx).trans (r.spine.pin ((g.zero mx).mp zx)).symm
      have b := (r.spine.pin zy).trans (r.spine.pin ((g.swap.zero ny).mp zy)).symm
      subst u v
      exact ⟨Iff.rfl,Iff.rfl⟩
    exact live (.inr ny')
  exact live (.inl nx)

theorem paired_reverse_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    (∀ M N, LinkedPair (Redo K e U) M N → LinkedPair K M N) ↔
      ¬ ¬ (∃ z, Intersects (Links K) e U z) := by
  intro K
  let S := Redo K e U
  constructor
  · intro reflects miss
    obtain ⟨M,N,g,x,u,y,z,m,v,no⟩ := Survival.coupled F r (K:=K) (fun _ _ _ => Iff.rfl)
    have all (a b : X) := (align_on_hit r cp read a b).mpr
      (fun hit => (miss hit).elim)
    have null := (Survival.singleton_iff F r cp read).mp miss
    have single : LinkedPair S M Eq := by
      refine ⟨⟨g.1.1,g.1.2.1,fun {_ _} _ k => ⟨fun _ => all k _,fun _ => all k _⟩⟩,
        (unit_motion S).1,?_⟩
      intro a b c d ma hb w
      change b=d at hb
      subst d
      have eq (h : a=o ∨ c=o) : a=c := by
        rcases h with ao|co
        · exact ao.trans (r.spine.pin ((g.zero ma).mp (ao.symm ▸ r.spine.origin))).symm
        exact (r.spine.pin ((g.zero ma).mpr (co.symm ▸ r.spine.origin))).trans co.symm
      exact ⟨⟨fun h => eq (.inl (null _ _ _ h).1) ▸ h,
              fun h => (eq (.inr (null _ _ _ h).1)).symm ▸ h⟩,
             ⟨fun h => eq (.inl (null _ _ _ h).2.1) ▸ h,
              fun h => (eq (.inr (null _ _ _ h).2.1)).symm ▸ h⟩⟩
    exact no (((reflects M Eq single).2.2 m (Eq.refl y) z).1.mp v)
  intro nn M N g
  have back (hit : ∃ z, Intersects (Links K) e U z) : LinkedPair K M N :=
    Survival.move_pair (K:=S) (fun x y z => (back_on_hit r cp read hit x y z).symm) g
  have lift {a b : X} (h : (∃ z, Intersects (Links K) e U z) → Aligned (Links K) a b) :
      Aligned (Links K) a b := (align_cases r a b).resolve_right (fun bad =>
        nn (fun hit => bad (h hit)))
  have labels (a b c d : X) (h : (∃ z, Intersects (Links K) e U z) → K a b (F c d)) :
      F a b = F c d :=
    (Polar.axis_split r.spine (cell_adjoint F r a b).radial
      (cell_adjoint F r c d).radial).resolve_right (fun ne => nn (fun hit => ne (h hit)))
  refine ⟨⟨g.1.1,g.1.2.1,?_⟩,⟨g.2.1.1,g.2.1.2.1,?_⟩,?_⟩
  · intro a b i k
    exact ⟨fun p => lift (fun hit => ((back hit).1.2.2 i k).mp p),
      fun p => lift (fun hit => ((back hit).1.2.2 i k).mpr p)⟩
  · intro a b i k
    exact ⟨fun p => lift (fun hit => ((back hit).2.1.2.2 i k).mp p),
      fun p => lift (fun hit => ((back hit).2.1.2.2 i k).mpr p)⟩
  intro a b c d m n z
  have e₁ := labels a b c d (fun hit => (((back hit).2.2 m n _).1).mpr rfl)
  have e₂ := labels b a d c (fun hit => (((back hit).2.2 m n _).2).mpr rfl)
  exact ⟨⟨fun w => e₁.symm.trans w,fun w => e₁.trans w⟩,
    ⟨fun w => e₂.symm.trans w,fun w => e₂.trans w⟩⟩

theorem paired_iff (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (cp : Copies F e o t) (read : RankTest.Readout F e o U) :
    let K := Entries F
    (∀ M N, LinkedPair (Redo K e U) M N ↔ LinkedPair K M N) ↔
      ¬ ¬ (∃ z, Intersects (Links K) e U z) := by
  intro K
  apply Iff.trans _ (paired_reverse_iff F r cp read)
  exact ⟨fun h M N => (h M N).mp,fun h M N => ⟨h M N,paired_forward r cp read⟩⟩

#print axioms paired_forward
#print axioms paired_reverse_iff
#print axioms paired_iff

end SymReturn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
