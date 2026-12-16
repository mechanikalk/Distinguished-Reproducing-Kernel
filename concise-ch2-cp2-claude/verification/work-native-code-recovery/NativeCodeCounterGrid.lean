import NativeCodeCounter

/-! The opposite phase gives two radial probes which distinguish the
two labels of the original phase. Covering both would force them to be
radial to one another. Only a collapsed grid survives. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
open NativeIncidencePlane (Radial Same Corner Grid AddPoint)
open Pt
variable {e f x y z a b : Pt} {r : Phase}

private theorem covered (g : LeanPencils Q e f) (he : Side r e) (hx : Side r x) :
    Radial Q e x := by
  obtain ⟨u,_,ru,_,same,_⟩ := g.cover x
  have atA := same _ (opposite_radial he (.inl rfl))
  have atB := same _ (opposite_radial he (.inr rfl))
  have hu : Side r u := probeA.mp (atA.mpr (probeA.mpr hx))
  have test : u=A r ↔ x=A r := probeB.symm.trans (atB.trans probeB)
  rcases hx with rfl|rfl
  · exact test.mpr rfl ▸ ru
  rcases hu with rfl|rfl
  · exact False.elim (Pt.noConfusion (test.mp rfl))
  · exact ru

private theorem cover_origin (g : LeanPencils Q e f) : e=origin := by
  have collapse {u v : Pt} {s : Phase} (hu : Side s u) (hv : Side s v)
      (rad : Radial Q u v) : u=v :=
    rad.resolve_right (fun no => no ⟨_,probeA.mpr hu,probeA.mpr hv⟩)
  cases e with
  | origin => rfl
  | A r =>
    have t := covered g (r:=r) (x:=B r) (.inl rfl) (.inr rfl)
    exact Pt.noConfusion (collapse (s:=r) (.inl rfl) (.inr rfl) t)
  | B r =>
    have t := covered g (r:=r) (x:=A r) (.inr rfl) (.inl rfl)
    exact Pt.noConfusion (collapse (s:=r) (.inr rfl) (.inl rfl) t)

private theorem all_radial (x : Pt) : Radial Q origin x :=
  .inr (fun ⟨_,hit,_⟩ => isolated _ hit)

private theorem same_zero (g : Same Q origin x y) : x=y :=
  row_eq (fun z => g z (all_radial z))

private theorem corner_zero (g : Corner Q origin f z) : f=origin := by
  obtain rfl := same_zero g.1
  have absent {s : Phase} (hf : Side s f) : False :=
    isolated _ ((g.2 _ (opposite_radial hf (.inl rfl))).mp (probeA.mpr hf))
  cases f with
  | origin => rfl
  | A _ => exact False.elim (absent (.inl rfl))
  | B _ => exact False.elim (absent (.inr rfl))

private theorem labels (g : Grid Q origin origin a b x) : a=x ∧ b=x := by
  obtain ⟨_,_,s,_,_,_,_,t,u⟩ := g
  exact ⟨same_zero s,(same_zero t).trans (same_zero u).symm⟩

private theorem no_motion (g : AddPoint Q origin origin x y z) : x=z := by
  obtain ⟨_,_,_,_,_,_,gx,_,⟨_,_,_,gw,corner,same⟩,_,gz⟩ := g
  obtain rfl := same_zero corner.1
  exact ((labels gx).1.symm.trans (labels gw).1).trans
    ((same_zero same).trans (labels gz).1)

theorem pencils_iff : LeanPencils Q e f ↔ e=origin ∧ f=origin := by
  constructor
  · intro g
    obtain rfl := cover_origin g
    obtain ⟨_,_,_,_,_,_,_,c,_⟩ := g.cover origin
    exact ⟨rfl,corner_zero c⟩
  · rintro ⟨rfl,rfl⟩
    have same (x : Pt) : Same Q origin x x := fun _ _ => Iff.rfl
    refine ⟨?_,fun _ _ _ _ g => (labels g).1.symm,fun _ _ _ => (symmetric _ _).mp,?_,?_⟩
    · exact fun x => ⟨x,x,all_radial _,all_radial _,same _,origin,x,
        ⟨same _,same _⟩,all_radial _,same _,same _⟩
    · intro _ _ _ _ _ _ _ _ gx gy gu gv _ hit
      have xu := (labels gx).1.symm.trans (labels gu).2
      have yv := (labels gy).1.symm.trans (labels gv).2
      exact xu ▸ yv ▸ hit
    · exact fun _ _ _ _ _ _ _ _ hit _ _ _ step => no_motion step ▸ hit

theorem no_moves (e f : Pt) : ¬ PencilMoves Q e f := by
  intro m
  obtain ⟨rfl,rfl⟩ := pencils_iff.mp m.grid
  exact Pt.noConfusion (labels (m.on_axis (all_radial (A .p0)) isolated)).2

theorem no_three (e f i : Pt) : ¬ Three Q e f i := by
  intro h
  obtain ⟨_,m,_⟩ := h.ground
  exact no_moves _ _ m

theorem no_book (e f i : Pt) : ¬ Axis.ConditionalBook Q e f i :=
  fun book => no_three e f i (pressure_iff.mp (Axis.conditional_iff.mp book))

#print axioms pencils_iff
#print axioms no_moves
#print axioms no_three
#print axioms no_book
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Orbit
