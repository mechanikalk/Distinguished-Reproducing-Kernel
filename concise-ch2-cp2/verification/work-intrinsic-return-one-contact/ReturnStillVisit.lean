import ReturnStillRotation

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

theorem still_split (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M) :
    (∀ x y, M x y → Same Q a x y) ∨ (∀ x y, M x y → ¬ Same Q a x y) := by
  rcases r.2 a b d with h|h|h
  · exact .inl h
  · exact .inr fun _ _ xy => mt_shift_neq sym d (h _ _ xy)
  right
  intro x y xy eq
  obtain ⟨u,v,w⟩ := h _ _ xy
  exact mt_shift_neq sym d (x:=y) (y:=x) ⟨v.symm,w.symm,u.symm⟩ (fun t rt => (eq t rt).symm)

theorem still_join (sym : ∀ x y, Q x y → Q y x)
    (r : still_rot Q M) (s : still_rot Q N) : still_rot Q (Chain M N) := by
  refine ⟨pmx_join r.1 s.1,?_⟩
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

theorem still_distinct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M)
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

theorem still_visit (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M)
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

theorem still_correct (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (r : still_rot Q M) (m : ∀ x y, M x y → ¬ Same Q a x y)
    (frozen : ∀ x y, M x y → Same Q c x y)
    (s : still_rot Q N) (n : ∀ x y, N x y → ¬ Same Q c x y) (e : X) :
    ∃ T z, still_rot Q T ∧ T e z ∧ Same Q a e z ∧ ¬ Same Q c e z := by
  obtain ⟨x,ex⟩ := s.1.1 e
  obtain ⟨y,xy⟩ := r.1.1 x
  obtain ⟨z,yz⟩ := r.1.1 y
  rcases still_visit sym d r m xy yz e with xe|ye|ze
  · exact ⟨N,x,s,ex,fun t rt => (xe _ rt).symm,n _ _ ex⟩
  · refine ⟨_,y,still_join sym s r,⟨x,ex,xy⟩,fun t rt => (ye _ rt).symm,?_⟩
    intro eq
    exact n _ _ ex fun t rt => (eq _ rt).trans (frozen _ _ xy t rt).symm
  refine ⟨_,z,still_join sym (still_join sym s r) r,⟨y,⟨x,ex,xy⟩,yz⟩,fun t rt => (ze _ rt).symm,?_⟩
  intro eq
  exact n _ _ ex fun t rt =>
    ((eq _ rt).trans (frozen _ _ yz t rt).symm).trans (frozen _ _ xy t rt).symm

theorem still_fixed (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (r : still_rot Q M)
    (bad : ∀ t, Q e t → ∀ a b, mt_st_dir Q a b → (t=a ∨ t=b) →
      (∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j) →
      (∀ x y, M x y → Same Q a x y) → False) : False := by
  obtain ⟨x,ex⟩ := r.1.1 e
  obtain ⟨y,xy⟩ := r.1.1 x
  have miss (t : X) (et : Q e t) : ¬ Q x t ∧ ¬ Q y t := by
    obtain ⟨a,b,d,choice,m⟩ := cover t et
    have diff := still_distinct sym d r ((still_split sym d r).resolve_left (bad t et a b d choice m)) ex xy
    rcases choice with eq|eq
    · subst t
      exact ⟨fun h => diff.1 (mt_equal sym d (.inl ⟨et,h⟩)),
        fun h => diff.2.1 (mt_equal sym d (.inl ⟨et,h⟩))⟩
    subst t
    exact ⟨fun h => diff.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩))),
      fun h => diff.2.1 (mt_equal sym d (.inr (.inl ⟨et,h⟩)))⟩
  have rx : Radial Q e x := .inr fun ⟨t,et,xt⟩ => (miss t et).1 xt
  have ry : Radial Q e y := .inr fun ⟨t,et,yt⟩ => (miss t et).2 yt
  have move := (still_split sym de r).resolve_left
    (fun hold => (miss e de.1).1 ((hold _ _ ex e (.inl rfl)).mp de.1))
  obtain ⟨u,v,w⟩ := still_distinct sym de r move ex xy
  have xo := (de.2.2.2.2.2.1 x rx).resolve_left fun p => u fun t _ => (p t).symm
  have yo := (de.2.2.2.2.2.1 y ry).resolve_left fun p => v fun t _ => (p t).symm
  exact w (fun t _ => (xo t).trans (yo t).symm)

theorem still_free (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (rotate : ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (p : X) (isolate : ∀ x, Same Q a p x → Same Q f p x → SameRow Q p x)
    (stop : ∀ T, still_rot Q T → (∀ x y, T x y → Same Q a x y) →
      (∀ x y, T x y → ¬ Same Q f x y) → False) : False := by
  obtain ⟨M,r,m⟩ := rotate
  apply still_fixed sym cover de r
  rintro _ _ c d cd _ ⟨N,s,n⟩ fixed
  obtain ⟨T,z,h,ez,read,diff⟩ := still_correct sym ab r m fixed s n p
  apply stop T h
  · exact (still_split sym ab h).resolve_right fun l => l _ _ ez read
  apply (still_split sym fg h).resolve_left
  intro q
  have eq := isolate z read (q _ _ ez)
  exact diff (fun t _ => eq t)

theorem still_rotation (sym : ∀ x y, Q x y → Q y x) (de : mt_st_dir Q e o)
    (m : pmx_map Q M) (eo : M e o) (oe : M o e)
    (d : Bridge Q Q D) (et : D e t) (ot : Q o t)
    (h : Bridge Q Q H) (ea : H e a) (ob : H o b) :
    ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j := by
  obtain ⟨c,tc⟩ := h.left t
  obtain ⟨v,ov⟩ := d.left o
  obtain ⟨w,vw⟩ := h.left v
  have k := rr_compose d h
  have ec : Chain D H e c := ⟨t,et,tc⟩
  have ow : Chain D H o w := ⟨v,ov,vw⟩
  have bc := (h.edge ob tc).mp ot
  exact still_product sym (mt_st_bridge de h ea ob) (pmx_push h m)
    ⟨e,o,ea,ob,eo⟩ ⟨o,e,ob,ea,oe⟩ (pmx_push k m)
    ⟨e,o,ec,ow,eo⟩ ⟨o,e,ow,ec,oe⟩ (sym _ _ bc)
    (fun wb => (mt_st_bridge de k ec ow).2.2.2.2.1 ⟨b,sym _ _ bc,wb⟩)

#print axioms still_split
#print axioms still_join
#print axioms still_distinct
#print axioms still_visit
#print axioms still_correct
#print axioms still_fixed
#print axioms still_free
#print axioms still_rotation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
