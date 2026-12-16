import ReturnMeetColours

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

/-- Composition preserves the three cyclic orders on every direction. -/
theorem mt_join (sym : ∀ x y, Q x y → Q y x)
    (r : mt_st_rot Q M) (s : mt_st_rot Q N) : mt_st_rot Q (Chain M N) := by
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨y,xy⟩ := r.1.total x
      obtain ⟨z,yz⟩ := s.1.total y
      exact ⟨z,y,xy,yz⟩
    · intro z
      obtain ⟨y,yz⟩ := s.1.onto z
      obtain ⟨x,xy⟩ := r.1.onto y
      exact ⟨x,y,xy,yz⟩
    rintro k x y u v nk ⟨i,xi,iy⟩ ⟨j,uj,jv⟩
    exact (r.1.compare nk xi uj).trans (s.1.compare nk iy jv)
  intro a b d
  rcases r.2 _ _ d with g|g|g <;> rcases s.2 _ _ d with h|h|h
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := (mt_colours sym d).mp (h y z yz)
    exact (mt_colours sym d).mpr ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := h y z yz
    exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := (mt_colours sym d).mp (g x y xy)
    have q := h y z yz
    exact ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := (mt_colours sym d).mp (h y z yz)
    exact ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact (mt_colours sym d).mpr ⟨p.1.trans q.2.1, p.2.1.trans q.2.2, p.2.2.trans q.1⟩
  · right; right
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := (mt_colours sym d).mp (h y z yz)
    exact ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩
  · left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact (mt_colours sym d).mpr ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩
  · right; left
    rintro x z ⟨y,xy,yz⟩
    have p := g x y xy
    have q := h y z yz
    exact ⟨p.1.trans q.2.2, p.2.1.trans q.1, p.2.2.trans q.2.1⟩

/-- The consecutive three readings of a moving direction are distinct. -/
theorem mt_distinct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y) (xy : M x y) (yz : M y z) :
    ¬ Same Q a x y ∧ ¬ Same Q a x z ∧ ¬ Same Q a y z := by
  refine ⟨move _ _ xy,?_,move _ _ yz⟩
  rcases r.2 _ _ d with h|h|h
  · exact (move _ _ xy (h _ _ xy)).elim
  · have p := h _ _ xy
    have q := h _ _ yz
    intro eq
    exact mt_shift_neq sym d (x:=z) (y:=x)
      ⟨(p.2.1.trans q.2.2).symm,(p.2.2.trans q.1).symm,(p.1.trans q.2.1).symm⟩
      (fun t rt => (eq _ rt).symm)
  have p := h _ _ xy
  have q := h _ _ yz
  exact mt_shift_neq sym d ⟨p.1.trans q.2.2,p.2.1.trans q.1,p.2.2.trans q.2.1⟩

theorem mt_visit (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y) (xy : M x y) (yz : M y z) (t : X) :
    Same Q a x t ∨ Same Q a y t ∨ Same Q a z t := by
  rcases r.2 _ _ d with h|h|h
  · exact (move _ _ xy (h _ _ xy)).elim
  · have p := h _ _ xy
    have q := h _ _ yz
    rcases d.2.2.2.2.2.2 x with hx|hx|hx <;> rcases d.2.2.2.2.2.2 t with ht|ht|ht
    · exact .inl (mt_equal sym d (.inl (⟨hx,ht⟩)))
    · exact .inr (.inl (mt_equal sym d (.inr (.inl (⟨p.1.mp hx,ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inr (⟨q.2.1.mp (p.1.mp hx),ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inl (⟨q.2.2.mp (p.2.1.mp hx),ht⟩))))
    · exact .inl (mt_equal sym d (.inr (.inl (⟨hx,ht⟩))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inr (⟨p.2.1.mp hx,ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inl (⟨p.2.2.mp hx,ht⟩))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inl (⟨q.1.mp (p.2.2.mp hx),ht⟩)))))
    · exact .inl (mt_equal sym d (.inr (.inr (⟨hx,ht⟩))))
  · have p := h _ _ xy
    have q := h _ _ yz
    rcases d.2.2.2.2.2.2 x with hx|hx|hx <;> rcases d.2.2.2.2.2.2 t with ht|ht|ht
    · exact .inl (mt_equal sym d (.inl (⟨hx,ht⟩)))
    · exact .inr (.inr (mt_equal sym d (.inr (.inl (⟨q.2.2.mp (p.1.mp hx),ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inr (⟨p.1.mp hx,ht⟩)))))
    · exact .inr (.inl (mt_equal sym d (.inl (⟨p.2.1.mp hx,ht⟩))))
    · exact .inl (mt_equal sym d (.inr (.inl (⟨hx,ht⟩))))
    · exact .inr (.inr (mt_equal sym d (.inr (.inr (⟨q.1.mp (p.2.1.mp hx),ht⟩)))))
    · exact .inr (.inr (mt_equal sym d (.inl (⟨q.2.1.mp (p.2.2.mp hx),ht⟩))))
    · exact .inr (.inl (mt_equal sym d (.inr (.inl (⟨p.2.2.mp hx,ht⟩)))))
    · exact .inl (mt_equal sym d (.inr (.inr (⟨hx,ht⟩))))

#print axioms mt_join
#print axioms mt_distinct
#print axioms mt_visit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
