import HistoryResolution


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

variable {S : X → Prop} {R : X → X → Prop} {n : Nat}

/-- In the closed range the exact response test is the table order.
    The reverse direction is witnessed by the ceiling, without a root choice. -/
theorem visible_iff (law : ReturnsAt K e f o) (row : K x x d) :
    Visible K e f m x ↔ NormBelow (Links K) e f d m := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  constructor
  · rintro ⟨i,j,w,u,hj,ji,resp,mw,eu⟩
    obtain ⟨v,h,kv,sw,wv,he⟩ := budget law hj ji resp
    obtain rfl := datum_functional law.datum _ _ _ _ row kv
    exact (norm_mul_iff p (unit_central ab) sw (responsive law hj resp) wv (ab mw)).mp
      (norm_trans p anc he eu)
  intro dm
  obtain ⟨w,wt,sw,_⟩ := weight law x 1
  obtain ⟨a,sa,add⟩ := dm
  obtain ⟨u,mw⟩ := p.product add.1 (norm_square_fixed p sw).1
  exact ⟨1,1,w,u,Nat.le_refl _,Nat.le_refl _,(represented law).mpr wt,mw,
    norm_mul p (unit_central ab) sw (ab ((at_ceiling law row).mp wt)) (ab mw)
      ⟨a,sa,add⟩⟩

/-- For a nontrivial diagonal, the ceiling value itself no longer suffices
    when the shell test is strict. -/
theorem interior (law : ReturnsAt K e f o) (row : K x x d) (ed : NormLess (Links K) e e d)
    (hj : 1 ≤ j) (ji : j < i) (r : Temperature.Response K e f x i j w)
    (mw : Times (Links K) e f m w u) (eu : NormBelow (Links K) e f e u) :
    NormLess (Links K) e d m := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  have le := (visible_iff law row).mp ⟨i,j,w,u,hj,Nat.le_of_lt ji,r,mw,eu⟩
  refine ⟨(norm_test p anc _ _).mpr le,?_⟩
  intro eq
  subst m
  obtain ⟨sw,d',a,b,k,hd,hw,bal⟩ := r
  obtain rfl := datum_functional law.datum _ _ _ _ row k
  have pow (n : Nat) : Power (Links K) e f e n e := by
    induction n with
    | zero => exact ⟨.inl rfl,rfl⟩
    | succ _ ih => exact ⟨e,ih,p.unit_left (.inl rfl)⟩
  obtain ⟨sd,lo,_⟩ := diagonal law row
  have lt := rational_cool p anc ab sd sw lo hj hd hw bal ji (depth_unit p) (pow j) ed
    u u (ab mw) (p.unit_left (product_axis mw))
  exact lt.2 (norm_antisymm p ((norm_test p anc _ _).mp lt.1) eu)

/-- The least scale for the current table is exactly the largest label of
    the next one. No current label can resolve the current maximum. -/
theorem exact_scale (law : ReturnsAt K e f o) (n : Nat) :
    ∃ x d, Growth.Stage K n x ∧ Mark (Links K) e x ∧ K x x d ∧
      Layer K n d ∧ Mark (Links K) e d ∧ NormLess (Links K) e x d ∧
      (∀ y, Growth.Stage K n y → NormBelow (Links K) e f y x ∧ ¬ Visible K e f y x) ∧
      (∀ y, Growth.Stage K (n+1) y → NormBelow (Links K) e f y d) ∧
      (∀ m, (∀ y, Growth.Stage K n y → Visible K e f m y) ↔ NormBelow (Links K) e f d m) ∧
      (1 ≤ n → ∀ (i j : Nat) (w m u : X), 1 ≤ j → j < i →
        Temperature.Response K e f x i j w → Times (Links K) e f m w u →
        NormBelow (Links K) e f e u → NormLess (Links K) e d m) := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  obtain ⟨x,sx,top⟩ := stage_max law n
  have mx := (top x sx).1
  obtain ⟨d,out,md,xd,bd⟩ := Growth.bound p anc ab mx
  have row := (ag _ _ _).mpr out
  have le := (norm_test p anc _ _).mp xd.1
  have no : ¬ NormBelow (Links K) e f d x := fun dx => xd.2 (norm_antisymm p le dx)
  refine ⟨x,d,sx,mx,row,⟨.inr ⟨x,x,sx,sx,row⟩,fun sd => no (top d sd).2⟩,md,xd,?_,?_,?_,?_⟩
  · intro y sy
    exact ⟨(top y sy).2,fun v => no (norm_trans p anc ((visible_iff law row).mp v) (top y sy).2)⟩
  · intro y sy
    change Growth.Step K (Growth.Stage K n) y at sy
    rcases sy with old|⟨a,b,sa,sb,k⟩
    · exact norm_trans p anc (top y old).2 le
    exact (bd a b y (top a sa).1 (top b sb).1 (top a sa).2 (top b sb).2 ((ag _ _ _).mp k)).2
  · intro m
    refine ⟨fun all => (visible_iff law row).mp (all x sx),?_⟩
    intro dm y sy
    obtain ⟨v,_,ky,_⟩ := Release.rises law y
    obtain ⟨my,yx⟩ := top y sy
    exact (visible_iff law ky).mpr (norm_trans p anc (bd y y v my my yx yx ((ag _ _ _).mp ky)).2 dm)
  intro hn i j w m u hj ji r mw eu
  have se : Growth.Stage K 1 e := .inr ⟨o,o,p.origin,p.origin,law.1.1 o⟩
  have ed := norm_strict_right p anc (top e (Growth.later hn se)).2 xd
  exact interior law row ed hj ji r mw eu

#print axioms visible_iff
#print axioms interior
#print axioms exact_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.History
