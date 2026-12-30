import BSzScan


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- The next proper divisor scan at n is zero. We test this on the
    iterates of the all-ones row, before any signed cancellation. -/
def BSzStop (Q : X → X → Prop) (e o : X) (W : X → X → Prop) (n : X) : Prop :=
  ∃ v, BInPass Q e o W n v ∧ SameRow Q v o

def BSzKeep (Q : X → X → Prop) (e o : X) (W F : X → X → Prop) (n x : X) : Prop :=
  (BSzStop Q e o W n ∧ F n x) ∨ (¬ BSzStop Q e o W n ∧ SameRow Q x o)

theorem bsz_cases (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BSzStop Q e o W n ∨ ¬ BSzStop Q e o W n := by
  obtain ⟨x,nx⟩ := (bin_data w data).1 n hn nn
  rcases hs_row_cases w x o with xo|ne
  · exact .inl ⟨x,nx,xo⟩
  right
  rintro ⟨y,ny,yo⟩
  exact ne (am_trans ((bin_data w data).2.2 n n x y hn nn am_refl nx ny) yo)

theorem bsz_move (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nm : SameRow Q n m) :
    BSzStop Q e o W n ↔ BSzStop Q e o W m := by
  have next := bin_data w data
  constructor
  · rintro ⟨x,nx,xo⟩
    obtain ⟨y,my⟩ := next.1 m (count_move w hn nm) (fun mo => nn (am_trans nm mo))
    exact ⟨y,my,am_trans (am_rev (next.2.2 n m x y hn nn nm nx my)) xo⟩
  rintro ⟨y,my,yo⟩
  obtain ⟨x,nx⟩ := next.1 n hn nn
  exact ⟨x,nx,am_trans (next.2.2 n m x y hn nn nm nx my) yo⟩

theorem bsz_keep (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (src : BOData Q e o F) : BOData Q e o (BSzKeep Q e o W F) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn nn
    rcases bsz_cases w data hn nn with stop|more
    · obtain ⟨v,nv⟩ := src.1 n hn nn
      exact ⟨v,.inl ⟨stop,nv⟩⟩
    exact ⟨o,.inr ⟨more,am_refl⟩⟩
  · rintro n x hn nn (⟨_,nx⟩|⟨_,xo⟩)
    · exact src.2.1 n x hn nn nx
    exact .inl (rc_null xo)
  rintro n m x y hn nn nm (⟨l,nx⟩|⟨l,xo⟩) (⟨r,my⟩|⟨r,yo⟩)
  · exact src.2.2 n m x y hn nn nm nx my
  · exact (r ((bsz_move w data hn nn nm).mp l)).elim
  · exact (l ((bsz_move w data hn nn nm).mpr r)).elim
  exact am_trans xo (am_rev yo)

theorem bsz_zero (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → W n x → rc_count Q e o x)
    (stop : BSzStop Q e o W n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dvd : CountDvd Q e o d n) (lt : Smaller Q e o d n) (dv : W d v) : SameRow Q v o := by
  obtain ⟨u,⟨a,_,an',scan⟩,uo⟩ := stop
  have ne : ¬ SameRow Q d n := fun eq => read_no_back w lt
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
  obtain ⟨g,hg,_,dg⟩ := lt
  exact bsz_scan_zero w data pos scan uo hd nd dvd (bqh_back w an' ⟨g,hg,dg⟩ ne) dv

theorem bsz_first (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (stop : BSzStop Q e o (BAOnes Q e) n) : SameRow Q n e := by
  rcases hs_row_cases w n e with eq|ne
  · exact eq
  exact (am_one_live w (bsz_zero w (ba_ones w) (bsz_pos w (bin_begin am_refl)) stop
    (count_one w) (am_one_live w) ⟨n,hn,am_one_left⟩
    (cd_drop w (count_one w) hn nn am_one_left ne) (v:=e) am_refl)).elim

/-- Along every proper divisor, one fewer pass suffices. -/
theorem bsz_down (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → W n x → rc_count Q e o x)
    (_hn : rc_count Q e o n) (_nn : ¬ SameRow Q n o)
    (stop : BSzStop Q e o (BInPass Q e o W) n)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dvd : CountDvd Q e o d n) (lt : Smaller Q e o d n) : BSzStop Q e o W d := by
  obtain ⟨v,dv⟩ := (bin_data w data).1 d hd nd
  have next := bin_data w data
  have zero : ∀ x, BInPass Q e o W d x → SameRow Q x o := by
    intro x dx
    exact bsz_zero w next (fun _ _ _ _ ⟨_,_,_,scan⟩ => bsz_div_scan w pos scan)
      stop hd nd dvd lt dx
  exact ⟨v,dv,zero v dv⟩

#print axioms BSzStop
#print axioms BSzKeep
#print axioms bsz_cases
#print axioms bsz_move
#print axioms bsz_keep
#print axioms bsz_zero
#print axioms bsz_first
#print axioms bsz_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
