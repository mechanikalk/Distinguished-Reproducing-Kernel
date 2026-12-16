import ReturnStillVisit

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

theorem still_route (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : still_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y) (x t : X) :
    ∃ T z, pmx_map Q T ∧ T x z ∧ Same Q a z t ∧ Same Q f x z := by
  obtain ⟨y,xy⟩ := r.1.1 x
  obtain ⟨z,yz⟩ := r.1.1 y
  rcases still_visit sym d r move xy yz t with h|h|h
  · exact ⟨Eq,x,⟨fun v => ⟨v,rfl⟩,fun v => ⟨v,rfl⟩,by
      rintro _ _ _ _ _ _ rfl rfl
      exact fun h => h⟩,rfl,h,fun _ _ => Iff.rfl⟩
  · exact ⟨M,y,r.1,xy,h,keep _ _ xy⟩
  exact ⟨_,z,(still_join sym r r).1,⟨y,xy,yz⟩,h,
    fun t rt => (keep _ _ xy _ rt).trans (keep _ _ yz t rt)⟩

/-- Transport the isolated row forward to any two requested readings.
Only these two ternary comparisons need to reflect. -/
theorem still_single (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (p : X) (iso : ∀ x, Same Q e p x → Same Q f p x → SameRow Q p x)
    (r : still_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : still_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y)
    {i j : X} (ei : Same Q e i j) (fi : Same Q f i j) : SameRow Q i j := by
  obtain ⟨T,z,t,pz,zi,_⟩ := still_route sym de r move keep p i
  obtain ⟨U,w,u,zw,wi,ze⟩ := still_route sym fg s swing hold z i
  have k := pmx_join t u
  have pw : Chain T U p w := ⟨z,pz,zw⟩
  have ew : Same Q e w i := fun l rl => (ze l rl).symm.trans (zi l rl)
  obtain ⟨a,ai⟩ := k.2.1 i
  obtain ⟨b,bj⟩ := k.2.1 j
  have pa := iso a ((still_compare sym de k pw ai).mpr ew) ((still_compare sym fg k pw ai).mpr wi)
  have pb := iso b ((still_compare sym de k pw bj).mpr (fun l rl => (ew l rl).trans (ei l rl)))
    ((still_compare sym fg k pw bj).mpr (fun l rl => (wi l rl).trans (fi l rl)))
  exact pmx_row sym k ai bj (fun i => (pa i).symm.trans (pb i))

theorem still_change (sym : ∀ x y, Q x y → Q y x)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (p : X) (iso : ∀ x, Same Q e p x → Same Q f p x → SameRow Q p x)
    (r : still_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : still_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y)
    (et : Q e t) (m : ∀ x y, M x y → (Q x t ↔ Q y t))
    (n : ∀ x y, N x y → (Q x t ↔ Q y t)) : False := by
  obtain ⟨u,eu⟩ := r.1.1 e
  obtain ⟨v,uv⟩ := r.1.1 u
  have visit : ∃ w, Same Q e w o ∧ Q w t := by
    rcases still_visit sym de r move eu uv o with h|h|h
    · exact ⟨e,h,et⟩
    · exact ⟨u,h,(m _ _ eu).mp et⟩
    exact ⟨v,h,(m _ _ uv).mp ((m _ _ eu).mp et)⟩
  obtain ⟨w,wo,wt⟩ := visit
  obtain ⟨x,wx⟩ := s.1.1 w
  obtain ⟨y,xy⟩ := s.1.1 x
  have no {z : X} (zt : Q z t) (a : Same Q e z o) (b : Same Q f z o) :=
    de.2.2.2.2.1 ⟨t,et,(still_single sym de fg p iso r move keep s swing hold a b t).mp zt⟩
  have xo : Same Q e x o := fun i hi => (hold w x wx i hi).symm.trans (wo i hi)
  have yo : Same Q e y o := fun i hi => (hold x y xy i hi).symm.trans (xo i hi)
  rcases still_visit sym fg s swing wx xy o with h|h|h
  · exact no wt wo h
  · exact no ((n _ _ wx).mp wt) xo h
  exact no ((n _ _ xy).mp ((n _ _ wx).mp wt)) yo h

theorem still_contact (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (r : still_rot Q M)
    (bad : ∀ t, Q e t → (∀ x y, M x y → (Q x t ↔ Q y t)) → False) : False := by
  apply still_fixed sym cover de r
  intro t et a b d p _ m
  apply bad t et
  intro x y xy
  exact m x y xy t (p.elim (fun eq => .inl eq.symm)
    (fun eq => eq.symm ▸ (show Radial Q a b from .inr d.2.2.2.2.1)))

theorem still_const (sym : ∀ x y, Q x y → Q y x)
    (ab : mt_st_dir Q a b) (p : t=a ∨ t=b)
    (r : still_rot Q M) (xy : M x y) (yz : M y z)
    (both : (Q x t ∧ Q y t) ∨ (Q x t ∧ Q z t) ∨ (Q y t ∧ Q z t)) :
    ∀ i j, M i j → (Q i t ↔ Q j t) := by
  have eq {c d : X} (h : Q c t ∧ Q d t) : Same Q a c d := by
    rcases p with rfl|rfl
    · exact mt_equal sym ab (.inl h)
    exact mt_equal sym ab (.inr (.inl h))
  rcases still_split sym ab r with m|w
  · intro i j ij
    apply m i j ij t
    rcases p with rfl|rfl
    · exact .inl rfl
    exact .inr ab.2.2.2.2.1
  obtain ⟨a1,a2,a3⟩ := still_distinct sym ab r w xy yz
  exact (both.elim (fun h => a1 (eq h))
    (fun k => k.elim (fun h => a2 (eq h)) (fun h => a3 (eq h)))).elim

theorem still_count (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, Q e x → ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b) ∧
      ∃ T, still_rot Q T ∧ ∀ i j, T i j → ¬ Same Q a i j)
    (de : mt_st_dir Q e o) (fg : mt_st_dir Q f g)
    (p : X) (iso : ∀ x, Same Q e p x → Same Q f p x → SameRow Q p x)
    (r : still_rot Q M) (move : ∀ x y, M x y → ¬ Same Q e x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : still_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q e x y) : False := by
  obtain ⟨x,ex⟩ := s.1.1 e
  obtain ⟨x',xx⟩ := s.1.1 x
  obtain ⟨y,xy⟩ := r.1.1 x
  obtain ⟨z,yz⟩ := r.1.1 y
  have all (t : X) (et : Q e t) :
      SameRow Q t e ∨ SameRow Q t x ∨ SameRow Q t x' := by
    have a := rb_shift_meet sym (sym _ _ et) de.1
    have b : Same Q e t x := fun j h => (a j h).trans (hold _ _ ex j h)
    have c : Same Q e t x' := fun j h => (b j h).trans (hold _ _ xx j h)
    rcases still_visit sym fg s swing ex xx t with h|h|h
    · exact .inl (still_single sym de fg p iso r move keep s swing hold a (fun j hj => (h j hj).symm))
    · exact .inr (.inl (still_single sym de fg p iso r move keep s swing hold b (fun j hj => (h j hj).symm)))
    exact .inr (.inr (still_single sym de fg p iso r move keep s swing hold c (fun j hj => (h j hj).symm)))
  have forbid {t : X} (et : Q e t) (frozen : ∀ i j, M i j → (Q i t ↔ Q j t)) (xt : Q x t) : False := by
    obtain ⟨a,b,d,pairing,_⟩ := cover t et
    exact still_change sym de fg p iso r move keep s swing hold et frozen
      (still_const sym d pairing s ex xx (.inl ⟨et,xt⟩))
  have sep {t : X} (et : Q e t) :
      ¬ ((Q x t ∧ Q y t) ∨ (Q x t ∧ Q z t) ∨ (Q y t ∧ Q z t)) := by
    intro pair
    obtain ⟨a,b,d,pairing,_⟩ := cover t et
    have fixed := still_const sym d pairing r xy yz pair
    exact forbid et fixed (pair.elim And.left fun h =>
      h.elim And.left (fun v => (fixed _ _ xy).mpr v.1))
  apply still_contact sym cover de r
  intro t et frozen
  apply still_contact sym cover de (still_join sym s r)
  intro u eu fixed
  apply still_contact sym cover de (still_join sym (still_join sym s r) r)
  intro v ev stop
  have yu := (fixed e y ⟨x,ex,xy⟩).mp eu
  have zv := (stop e z ⟨y,⟨x,ex,xy⟩,yz⟩).mp ev
  have xe := (hold _ _ ex e (.inl rfl)).mp de.1
  have go {i j k : X} (same : SameRow Q i j) (ki : Q k i) : Q k j :=
    sym _ _ ((same _).mp (sym _ _ ki))
  have neT : ¬ SameRow Q t e := fun h => forbid et frozen (go (fun j => (h j).symm) xe)
  have neU : ¬ SameRow Q u e := fun h => sep de.1 (.inl ⟨xe,go h yu⟩)
  have neV : ¬ SameRow Q v e := fun h => sep de.1 (.inr (.inl ⟨xe,go h zv⟩))
  have lift {i j k : X} (ik : SameRow Q i k) (jk : SameRow Q j k) : SameRow Q i j :=
    fun w => (ik w).trans (jk w).symm
  have offU : ¬ SameRow Q u t := fun h =>
    forbid et frozen ((frozen _ _ xy).mpr (go h yu))
  have offV : ¬ SameRow Q v t := fun h =>
    forbid et frozen ((frozen _ _ xy).mpr ((frozen _ _ yz).mpr (go h zv)))
  have clash : ¬ SameRow Q v u := fun h => sep eu (.inr (.inr ⟨yu,go h zv⟩))
  have a := (all u eu).resolve_left neU
  have b := (all v ev).resolve_left neV
  rcases (all t et).resolve_left neT with h|h
  · exact clash (lift (b.resolve_left (fun i => offV (lift i h))) (a.resolve_left (fun i => offU (lift i h))))
  exact clash (lift (b.resolve_right (fun i => offV (lift i h))) (a.resolve_right (fun i => offU (lift i h))))

#print axioms still_route
#print axioms still_single
#print axioms still_change
#print axioms still_contact
#print axioms still_const
#print axioms still_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
