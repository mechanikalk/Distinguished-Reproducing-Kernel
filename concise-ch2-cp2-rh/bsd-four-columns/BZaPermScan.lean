import BYzModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Compare entries only at the labels actually visited by the scan. -/
theorem bza_match (w : rw_marked Q e o f M D P) (dg : BYzData Q e o G)
    (law : ∀ x a b, rc_count Q e o x → Smaller Q e o x p → F x a → G x b → SameRow Q a b)
    (left : BYzSum Q e o p F u) (right : BYzSum Q e o p G v) : SameRow Q u v := by
  refine bo_prefix w am_refl ?_ left right am_refl
  rintro i j a b hi ni ip ij ⟨x,xi,xa⟩ ⟨y,yj,yb⟩
  have hx := byz_before w hi ni xi
  obtain ⟨c,xc⟩ := dg.1 x hx
  have xp := bh_up w ⟨e,count_one w,am_one_live w,xi⟩ ip
  exact am_trans (law x a c hx xp xa xc)
    (dg.2.2 x y c b hx (rc_injective w xi yj ij) xc yb)

/-- A single occupied position pays exactly its own signed entry. -/
theorem bza_single (w : rw_marked Q e o f M D P) (df : BYzData Q e o F)
    (hx : rc_count Q e o x) (xp : Smaller Q e o x p) (hit : F x a)
    (zero : ∀ y b, rc_count Q e o y → Smaller Q e o y p → ¬ SameRow Q y x →
      F y b → SameRow Q b o) (read : BYzSum Q e o p F u) : SameRow Q a u := by
  obtain ⟨i,xi⟩ := (an_group w).reversible.toProbeSum.total x e
  refine bqr_single w (byz_step w df) (rc_succ hx xi) (roc_live w hx xi)
    (bcv_less w xp xi) ⟨x,xi,hit⟩ ?_ read
  rintro j b hj nj jp ne ⟨y,yj,yb⟩
  exact zero y b (byz_before w hj nj yj) (bh_up w ⟨e,count_one w,am_one_live w,yj⟩ jp)
    (fun yx => ne ((an_group w).single ((ag_rows w yx am_refl am_refl).mp yj) xi)) yb

theorem bza_perm_gate (df : BYzData Q e o F)
    (test : ∀ x, rc_count Q e o x → C x ∨ ¬ C x)
    (move : ∀ x y, C x → SameRow Q x y → C y) :
    BYzData Q e o (fun x a => (C x ∧ F x a) ∨ (¬ C x ∧ SameRow Q a o)) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases test x hx with yes|no
    · obtain ⟨a,xa⟩ := df.1 x hx
      exact ⟨a,.inl ⟨yes,xa⟩⟩
    exact ⟨o,.inr ⟨no,am_refl⟩⟩
  · rintro x a hx (⟨_,xa⟩|⟨_,ao⟩)
    · exact df.2.1 x a hx xa
    exact .inl (rc_null ao)
  rintro x y a b hx xy (⟨yes,xa⟩|⟨no,ao⟩) right
  · exact df.2.2 x y a b hx xy xa (right.resolve_right
      (fun miss => miss.1 (move x y yes xy))).2
  exact am_trans ao (am_rev (right.resolve_left
    (fun hit => no (move y x hit.1 (am_rev xy)))).2)

/-- Each input has one output, and each output one input. Scan the
    signed entries on these pairs in the two possible orders. -/
theorem bza_perm_matrix (w : rw_marked Q e o f M D P) (hp : rc_count Q e o p)
    (src : BCvRange Q e o p R) (dst : BCvRange Q e o p (fun y x => R x y))
    (decide : ∀ x y, rc_count Q e o x → rc_count Q e o y → R x y ∨ ¬ R x y)
    (df : BYzData Q e o F) (dg : BYzData Q e o G)
    (law : ∀ x y a b, rc_count Q e o x → Smaller Q e o x p →
      rc_count Q e o y → Smaller Q e o y p → R x y → F x a → G y b → SameRow Q a b)
    (left : BYzSum Q e o p F u) (right : BYzSum Q e o p G v) : SameRow Q u v := by
  let L := fun x y a => (R x y ∧ F x a) ∨ (¬ R x y ∧ SameRow Q a o)
  have rows : ∀ x, rc_count Q e o x → BYzData Q e o (L x) := by
    intro x hx
    have fixed : BYzData Q e o (fun _ a => F x a) :=
      ⟨fun _ _ => df.1 x hx,fun _ a _ => df.2.1 x a hx,
        fun _ _ a b _ _ => df.2.2 x x a b hx am_refl⟩
    exact bza_perm_gate (C:=R x) fixed (fun y hy => decide x y hx hy)
      (fun y z hit yz => src.2.2 x x y z hit am_refl yz)
  have cols : ∀ y, rc_count Q e o y → BYzData Q e o (fun x a => L x y a) := by
    intro y hy
    exact bza_perm_gate (C:=fun x => R x y) df (fun x hx => decide x y hx hy)
      (fun x z hit xz => src.2.2 x z y y hit xz am_refl)
  have top := byz_sums (R':=L) w rows cols hp
  have side := byz_sums (R':=fun y x a => L x y a) w cols rows hp
  obtain ⟨i,first⟩ := byz_exist w top hp
  obtain ⟨j,last⟩ := byz_exist w side hp
  have ui : SameRow Q u i := by
    refine bza_match w top ?_ left first
    intro x a b hx xp xa scan
    obtain ⟨y,hy,yp,hit⟩ := src.1 x hx
    refine bza_single w (rows x hx) hy yp (.inl ⟨hit,xa⟩) ?_ scan
    intro z c hz zp ne cell
    exact (cell.resolve_left (fun yes => ne (src.2.1 x z y hz hy zp yp yes.1 hit))).2
  have jv : SameRow Q j v := by
    refine bza_match w dg ?_ last right
    intro y c b hy yp scan yb
    obtain ⟨x,hx,xp,hit⟩ := dst.1 y hy
    obtain ⟨a,xa⟩ := df.1 x hx
    refine am_trans (am_rev (bza_single w (cols y hy) hx xp (.inl ⟨hit,xa⟩) ?_ scan))
      (law x y a b hx xp hy yp hit xa yb)
    intro z d hz zp ne cell
    exact (cell.resolve_left (fun yes => ne (dst.2.1 y z x hz hx zp xp yes.1 hit))).2
  exact am_trans ui (am_trans (byz_swap (R':=L) w rows cols hp hp first last) jv)

#print axioms bza_match
#print axioms bza_single
#print axioms bza_perm_gate
#print axioms bza_perm_matrix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
