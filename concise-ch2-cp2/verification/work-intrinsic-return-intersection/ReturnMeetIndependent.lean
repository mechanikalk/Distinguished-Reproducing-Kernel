import ReturnMeetCompose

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

variable {g : X}

/-- A motion acting by a cycle everywhere would take the reference to
two distinct rows on its own direction, both different from the reference. -/
theorem mt_some_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (de : mt_st_dir Q e o) (r : mt_st_rot Q M)
    (bad : ∀ a b, mt_st_dir Q a b → (∀ x y, M x y → Same Q a x y) → False) :
    False := by
  obtain ⟨x,ex⟩ := r.1.total e
  obtain ⟨y,xy⟩ := r.1.total x
  have all (a b : X) (d : mt_st_dir Q a b) :=
    mt_distinct sym d r ((mt_split sym d r).resolve_left (bad a b d)) ex xy
  have miss (t : X) (et : Q e t) : ¬ Q x t ∧ ¬ Q y t := by
    obtain ⟨a,b,d,rfl|rfl⟩ := cover t
    · exact ⟨fun h => (all _ _ d).1 (mt_equal sym d (.inl ⟨et,h⟩)),
        fun h => (all _ _ d).2.1 (mt_equal sym d (.inl ⟨et,h⟩))⟩
    exact ⟨fun h => (all _ _ d).1 (mt_equal sym d (.inr (.inl ⟨et,h⟩))),
      fun h => (all _ _ d).2.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩)))⟩
  have rx : Radial Q e x := .inr fun ⟨t,et,xt⟩ => (miss t et).1 xt
  have ry : Radial Q e y := .inr fun ⟨t,et,yt⟩ => (miss t et).2 yt
  obtain ⟨u,v,w⟩ := all e o de
  have xo := (de.2.2.2.2.2.1 x rx).resolve_left fun p => u fun t _ => (p t).symm
  have yo := (de.2.2.2.2.2.1 y ry).resolve_left fun p => v fun t _ => (p t).symm
  exact w (fun t _ => (xo t).trans (yo t).symm)

/-- Correct the new displacement by zero, one or two applications
of the first cycle. The correction fixes the chosen reading at e
and leaves the change on a second direction intact. -/
theorem mt_correct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (r : mt_st_rot Q M) (m : ∀ x y, M x y → ¬ Same Q a x y)
    (frozen : ∀ x y, M x y → Same Q c x y)
    (s : mt_st_rot Q N) (n : ∀ x y, N x y → ¬ Same Q c x y) (e : X) :
    ∃ T z, mt_st_rot Q T ∧ T e z ∧ Same Q a e z ∧ ¬ Same Q c e z := by
  obtain ⟨x,ex⟩ := s.1.total e
  obtain ⟨y,xy⟩ := r.1.total x
  obtain ⟨z,yz⟩ := r.1.total y
  rcases mt_visit sym d r m xy yz e with xe|ye|ze
  · exact ⟨N,x,s,ex,fun t rt => (xe _ rt).symm,n _ _ ex⟩
  · refine ⟨_,y,mt_join sym s r,⟨x,ex,xy⟩,fun t rt => (ye _ rt).symm,?_⟩
    intro eq
    exact n _ _ ex fun t rt => (eq _ rt).trans (frozen _ _ xy t rt).symm
  refine ⟨_,z,mt_join sym (mt_join sym s r) r,⟨y,⟨x,ex,xy⟩,yz⟩,fun t rt => (ze _ rt).symm,?_⟩
  intro eq
  exact n _ _ ex fun t rt =>
    ((eq _ rt).trans (frozen _ _ yz t rt).symm).trans (frozen _ _ xy t rt).symm

/-- If two readings isolate the reference then one direction may
be cycled with the other held fixed. Only elimination into False is
needed, so the proof never assumes a way to search all directions. -/
theorem mt_free (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (de : mt_st_dir Q e o) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (stop : ∀ T, mt_st_rot Q T → (∀ x y, T x y → Same Q a x y) →
      (∀ x y, T x y → ¬ Same Q f x y) → False) : False := by
  obtain ⟨M,r,m⟩ := rotate _ _ ab
  apply mt_some_fixed sym cover de r
  intro c d cd fixed
  obtain ⟨N,s,n⟩ := rotate _ _ cd
  obtain ⟨T,z,h,ez,read,diff⟩ := mt_correct sym ab r m fixed s n e
  apply stop T h
  · exact (mt_split sym ab h).resolve_right fun l => l _ _ ez read
  apply (mt_split sym fg h).resolve_left
  intro q
  have eq := isolate z read (q _ _ ez)
  subst z
  exact diff (fun _ _ => Iff.rfl)

#print axioms mt_some_fixed
#print axioms mt_correct
#print axioms mt_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
