import ReturnMotionCompact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A system with at most three readings has at most two after
merging two distinct readings. -/
theorem pmr_collapse (r : X → X → Prop) (sym : ∀ {x y}, r x y → r y x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (cover : ∀ i, r i a ∨ r i b ∨ r i c)
    (xy : ¬ r x y)
    (ix : ¬ r i x) (iy : ¬ r i y) (jx : ¬ r j x) (jy : ¬ r j y) : r i j := by
  have same {s t z} (p : r s z) (q : r t z) := trans p (sym q)
  have two {a b} (px : r x a) (py : r y b) (c : X)
      (u : r i a ∨ r i b ∨ r i c) (v : r j a ∨ r j b ∨ r j c) : r i j :=
    same ((u.resolve_left fun k => ix (same k px)).resolve_left fun k => iy (same k py))
      ((v.resolve_left fun k => jx (same k px)).resolve_left fun k => jy (same k py))
  have one {a b c} (px : r x a)
      (u : r i a ∨ r i b ∨ r i c) (v : r j a ∨ r j b ∨ r j c)
      (w : r y a ∨ r y b ∨ r y c) : r i j := by
    rcases w.resolve_left (fun z => xy (same px z)) with h|h
    · exact two px h c u v
    exact two px h b (u.imp_right Or.symm) (v.imp_right Or.symm)
  have rotate {a b c i} (u : r i a ∨ r i b ∨ r i c) : r i b ∨ r i c ∨ r i a :=
    u.elim (fun k => .inr (.inr k)) (fun k => k.imp_right Or.inl)
  rcases cover x with p|p|p
  · exact one p (cover i) (cover j) (cover y)
  · exact one p (rotate (cover i)) (rotate (cover j)) (rotate (cover y))
  exact one p (rotate (rotate (cover i))) (rotate (rotate (cover j))) (rotate (rotate (cover y)))

theorem pmr_three (r : X → X → Prop) (sym : ∀ {x y}, r x y → r y x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (cover : ∀ i, r i a ∨ r i b ∨ r i c)
    (ab : ¬ r a b) (ac : ¬ r a c) (bc : ¬ r b c)
    (onto : ∀ t, ∃ z, M z t)
    (step : ∀ {x y z w}, M x y → M z w → r x z → r y w)
    (xu : M x u) (yv : M y v) (xy : ¬ r x y) (uv : r u v) : False := by
  have few {j k} (ju : ¬ r j u) (ku : ¬ r k u) : r j k := by
    obtain ⟨p,pj⟩ := onto j
    obtain ⟨q,qk⟩ := onto k
    exact step pj qk (pmr_collapse r sym trans cover xy (fun h => ju (step pj xu h))
      (fun h => ju (trans (step pj yv h) (sym uv))) (fun h => ku (step qk xu h))
      (fun h => ku (trans (step qk yv h) (sym uv))))
  rcases cover u with ua|ub|uc
  · exact bc (few (fun h => ab (sym (trans h ua))) (fun h => ac (sym (trans h ua))))
  · exact ac (few (fun h => ab (trans h ub)) (fun h => bc (sym (trans h ub))))
  exact ab (few (fun h => ac (trans h uc)) (fun h => bc (trans h uc)))

#print axioms pmr_collapse
#print axioms pmr_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
