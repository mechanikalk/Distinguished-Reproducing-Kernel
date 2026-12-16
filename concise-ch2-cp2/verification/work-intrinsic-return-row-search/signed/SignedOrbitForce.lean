import SignedOrbitExchange
import SignedCrossFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Forget the common second input. Composing the two first legs
    gives transitivity on the live axis, before using reversibility. -/
theorem hs_orbit_axes (zero : Origin Q o) (test : hs_interchange Q e)
    {a : X} (al : Aligned Q e a) :
    SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a := by
  rcases test a al with blank|⟨u,v,⟨H,G,h,eu,_⟩,A,B,g,ua,_⟩
  · exact .inl (fun t => ⟨fun h => (zero t h).elim,fun h => (blank t h).elim⟩)
  exact .inr ⟨_,_,pmv_join h g,u,eu,ua⟩

theorem hs_orbit_reflect (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x)
    (test : hs_interchange Q e) (h : pmv_pair Q H G) : sc_pair Q H G :=
  rw_motion_reflect sym (fun al => hs_orbit_axes zero test al) off h

/-- Both partners take v to the same mark. Reverse both pairs and
    exchange their slots. Agreement at the mark then determines the
    first legs everywhere, including at the intermediate point. -/
theorem hs_orbit_agree (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H G, pmv_pair Q H G ∧ H e a)
    (off : ¬ ∀ x, Aligned Q e x)
    (first : pmv_pair Q H G) (second : pmv_pair Q A B) (ve : G v e) (ve' : B v e) :
    ∀ {x y z}, H x y → A x z → SameRow Q y z := by
  have h := rw_motion_reflect sym axes off first
  have g := rw_motion_reflect sym axes off second
  have same := hs_pair_faithful sym axes off
    (rb_shift_back (sc_swap sym h)) (rb_shift_back (sc_swap sym g)) ve ve'
  exact fun {_ _ _} xy xz => same.2 xy xz

/-- The two witnesses need not have been the same relation. The
    proof constructs one relation which can actually be used twice. -/
theorem hs_orbit_roots (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x) (test : hs_interchange Q e) :
    ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a := by
  intro a al
  rcases test a al with blank|⟨u,v,⟨H,G,h,eu,ve⟩,A,B,g,ua,ve'⟩
  · exact .inl blank
  obtain ⟨z,uz⟩ := h.1.1 u
  have za := hs_orbit_agree sym (fun al => hs_orbit_axes zero test al) off h g ve ve' uz ua
  obtain ⟨U,p,sat⟩ := ge_saturate (hs_orbit_reflect sym zero off test h)
  exact .inr ⟨U,G,u,p,sat _ _ _ eu (fun _ => Iff.rfl),sat _ _ _ uz za⟩

/-- Repeating one first leg supplies the two placements. The second
    leg supplies the shared input by coverage. -/
theorem hs_orbit_of_roots
    (roots : ∀ a, Aligned Q e a → Origin Q a ∨ ∃ H G i, sc_pair Q H G ∧ H e i ∧ H i a) :
    hs_interchange Q e := by
  intro a al
  rcases roots a al with blank|⟨H,G,u,h,eu,ua⟩
  · exact .inl blank
  obtain ⟨v,ve⟩ := h.2.1.2.1 e
  exact .inr ⟨u,v,⟨H,G,pmv_of h,eu,ve⟩,H,G,pmv_of h,ua,ve⟩

/-- A second route to closure. This uses only reflection of contacts
    and the crossing argument and does not identify the first legs. -/
theorem hs_orbit_closure (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x)
    (test : hs_interchange Q e) : hs_axis_closure Q e := by
  intro S se stable a al
  rcases test a al with blank|⟨u,v,⟨H,G,h,eu,ve⟩,A,B,g,ua,ve'⟩
  · exact .inl blank
  have first := hs_orbit_reflect sym zero off test h
  have second := hs_orbit_reflect sym zero off test g
  exact .inr (hs_orbit_pass sym stable first second eu ve ua ve' se)

/-- A single pair factors both legs of the given motion at every
    input. Include each original output name, even with repeated rows.
    The two steps may use arbitrary intermediate names. -/
theorem hs_orbit_factor (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (off : ¬ ∀ x, Aligned Q e x) (ne : ¬ Origin Q e)
    (test : hs_interchange Q e) (m : pmv_pair Q H G) :
    ∃ U V, sc_pair Q U V ∧
      (∀ {x y}, H x y → Chain U U x y) ∧ (∀ {x y}, G x y → Chain V V x y) := by
  have h := hs_orbit_reflect sym zero off test m
  obtain ⟨a,ea⟩ := h.1.1 e
  rcases hs_orbit_roots sym zero off test a (LineMotion.aligned h.1 ea) with blank|⟨A,B,i,p,ei,ia⟩
  · exact (ne ((sc_origin h ea).mpr blank)).elim
  have pp := sc_join p p
  have agree := hs_pair_faithful sym (fun al => hs_orbit_axes zero test al) off
    pp h ⟨i,ei,ia⟩ ea
  obtain ⟨U,up,us⟩ := ge_saturate p
  obtain ⟨V,vp,vs⟩ := ge_saturate (sc_swap sym up)
  refine ⟨U,V,sc_swap sym vp,?_,?_⟩
  · intro x y xy
    obtain ⟨j,xj⟩ := p.1.1 x
    obtain ⟨b,jb⟩ := p.1.1 j
    exact ⟨j,us _ _ _ xj (fun _ => Iff.rfl),us _ _ _ jb (agree.1 ⟨j,xj,jb⟩ xy)⟩
  intro x y xy
  obtain ⟨j,xj⟩ := p.2.1.1 x
  obtain ⟨b,jb⟩ := p.2.1.1 j
  obtain ⟨z,zy⟩ := pp.2.1.2.1 y
  have zx := agree.2 zy xy
  have byrow := rw_pair_congr (sc_swap sym pp) ⟨j,xj,jb⟩ zy (fun t => (zx t).symm)
  exact ⟨j,vs _ _ _ xj (fun _ => Iff.rfl),vs _ _ _ jb byrow⟩

#print axioms hs_orbit_axes
#print axioms hs_orbit_reflect
#print axioms hs_orbit_agree
#print axioms hs_orbit_roots
#print axioms hs_orbit_of_roots
#print axioms hs_orbit_closure
#print axioms hs_orbit_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
