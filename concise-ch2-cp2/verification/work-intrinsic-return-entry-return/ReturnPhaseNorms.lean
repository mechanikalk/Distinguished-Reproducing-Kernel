import ReturnPhaseTraces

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

/-- The only entries inspected have the form i + N and i* + N for
a single nonreal phase i and varying norm N. A unitary may carry
the first entry to either one. The other orientation is not tested. -/
theorem zph_return (p : Spine Q e f o)
    (root : ∀ a, Radial Q e a → ∃ r, Times Q e f r r a)
    (ij : Adjoint Q e f i j) (ne : i ≠ j) :
    Abelian Q e f ↔
    ∀ {x y a b c z}, Adjoint Q e f x y → Times Q e f x y e → SquareValue Q e f a →
      Plus Q e f i a b → Plus Q e f j a c →
      Times Q e f x b z → Times Q e f b x z ∨ Times Q e f c x z := by
  constructor
  · intro ab x y a b c z _ _ _ _ _ h
    exact .inl (ab h)
  intro pair
  have mixed : MixedCommute Q e f o := by
    intro a u v aa uv zero
    refine skew_commute p aa.1 ?_ uv zero
    intro x y xy unit
    obtain ⟨_,xa,ax⟩ := zph_fixed p xy.radial
      (fun n => zph_difference p ij xy unit (fun k a b h => pair xy unit k a b h) n) aa
    exact ⟨_,ax,xa⟩
  have m : NormsCentral Q e f := mixed_norms p mixed
  have ops := Seed.moves p.incidence p.moves
  have zero : SquareValue Q e f o := ⟨_,_,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
  have units {a b} (ab : Adjoint Q e f a b) (one : Times Q e f a b e) : CommutesAt Q e f i a :=
    zph_units p m root ij (fun xy u h => pair xy u zero
      (ops.plus_zero ij.radial p.origin) (ops.plus_zero ij.1 p.origin) h) ab one
  exact fun {_ _ _} u => centre_abelian p m ij ne
    (fun h => zph_centre p m ij.radial units h) u

/-- The chart is produced from pre-cycle data. Exact return of the
unordered shifted norm readings is equivalent to the missing cycle. -/
theorem zph_before (h : pmx_base Q e o M) (r : rg_recur Q M)
    (pair : pmv_pair Q P J) (ei : P e i) (je : J j e) (it : Q i t) (jt : ¬ Q j t) :
    ∃ (D N : X → X → Prop) (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop)
      (E I O n r s : Y),
      sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o N ∧
      Bridge (ProbeHit Q D) R F ∧ (∀ a b, SameRow R a b → a=b) ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Anchor R E ∧ Plus R E I E n O ∧ Times R E I r r n ∧
      Adjoint R E I r s ∧ r ≠ s ∧
      ((∀ A B, pmv_pair Q A B →
        let T := fun x y => ∃ z, B z x ∧ P z y
        ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) ↔ pmx_datum Q) ∧
      (pmx_datum Q ↔
        ∀ {x y a b c z}, Adjoint R E I x y → Times R E I x y E → SquareValue R E I a →
          Plus R E I r a b → Plus R E I s a c →
          Times R E I x b z → Times R E I b x z ∨ Times R E I c x z) := by
  obtain ⟨D,N,Y,R,F,E,I,O,n,l,s,d,g,q,sep,de,dz,p,anc,neg,sq,ij,ne,
    cycle,ab,_,_,_,root,_⟩ := pmx_before h r pair ei je it jt
  exact ⟨D,N,Y,R,F,E,I,O,n,l,s,d,g,q,sep,de,dz,p,anc,neg,sq,ij,ne,
    cycle,ab.trans (zph_return p root ij ne)⟩

#print axioms zph_return
#print axioms zph_before
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

