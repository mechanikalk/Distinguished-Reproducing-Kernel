import NativeCodeInfiniteRows

/-! A local obstruction to coverage. Any two targets sharing the same
radial probe as the mark must agree on every radial probe. The two
labels A and B in the mark's own phase violate this condition. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
open NativeIncidencePlane (Radial Same Corner Grid AddPoint)
open Pt
variable {e f x y z a b : Pt}

private theorem pinned (g : LeanPencils Q e f) (r₁ : Radial Q e a)
    (ea : Q e a) (xa : Q x a) : Same Q e e x := by
  obtain ⟨u,_,ru,_,same,_⟩ := g.cover x
  have eq : e=u := ru.resolve_right (fun no => no ⟨a,ea,(same _ r₁).mpr xa⟩)
  exact eq.symm ▸ same

private theorem cover_origin (g : LeanPencils Q e f) : e=origin := by
  have absent {s : Orbit.Phase} (he : Orbit.Side s (tag e)) : False := by
    let n := block e
    have radialA := radial (Orbit.opposite_radial he (.inl rfl))
    have radialB := radial (Orbit.opposite_radial he (.inr rfl))
    have hit := (probe rfl).mpr (Orbit.probeA.mpr he)
    have m := pinned g radialA hit (x:=A n s)
      ((probe rfl).mpr (Orbit.probeA.mpr (.inl rfl)))
    have k := pinned g radialA hit (x:=B n s)
      ((probe rfl).mpr (Orbit.probeA.mpr (.inr rfl)))
    have p := (m _ radialB).mpr ((probe rfl).mpr (Orbit.probeB.mpr rfl))
    exact Orbit.qBB _ _ ((probe rfl).mp ((k _ radialB).mp p))
  cases e with
  | origin => rfl
  | A _ s => exact False.elim (absent (s:=s) (.inl rfl))
  | B _ s => exact False.elim (absent (s:=s) (.inr rfl))

private theorem all_radial (x : Pt) : Radial Q origin x :=
  .inr (fun ⟨_,hit,_⟩ => isolated _ hit)

private theorem same_zero (g : Same Q origin x y) : x=y :=
  row_eq (fun z => g z (all_radial z))

private theorem corner_zero (g : Corner Q origin f z) : f=origin := by
  obtain rfl := same_zero g.1
  have absent {s : Orbit.Phase} (hf : Orbit.Side s (tag f)) : False :=
    isolated _ ((g.2 _ (radial (Orbit.opposite_radial hf (.inl rfl)))).mp
      ((probe rfl).mpr (Orbit.probeA.mpr hf)))
  cases f with
  | origin => rfl
  | A _ s => exact False.elim (absent (s:=s) (.inl rfl))
  | B _ s => exact False.elim (absent (s:=s) (.inr rfl))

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
  exact Pt.noConfusion (labels (m.on_axis (all_radial (A 0 .p0)) isolated)).2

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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Many
