import FoldPairing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same)
open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

variable {X : Type} {Q : X → X → Prop} {e o f : X} {K L : X → X → X → Prop}

variable {x y z a b c r t : X}

/-- The adjoint is exactly the pairing at the reference. Both directions
    act on literal scalar names, including the blank. -/
theorem hs_local_adjoint (s : hs_exact_local Q e o) (ea : Aligned Q e a) :
    ∃ b, Aligned Q e b ∧ ∀ c, (am_star Q e o a c ↔ c=b) ∧
      (am_star Q e o c a ↔ c=b) ∧ (ap_value Q e o e a c ↔ c=b) := by
  obtain ⟨_,off,access,_,_⟩ := hs_exact_local_base s
  have rev {u v : X} (st : am_star Q e o u v) : am_star Q e o v u := by
    rcases st with ⟨uo,vo⟩|⟨H,J,p,eu,ve⟩
    · exact .inl ⟨vo,uo⟩
    exact .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap s.1 (rw_motion_reflect s.1 access off p))),ve,eu⟩
  have read {b : X} (st : am_star Q e o a b) : ap_value Q e o e a b := by
    rcases st with ⟨ao,bo⟩|⟨H,J,h,ha,be⟩
    · refine ⟨am_along (hs_axis_zero s.2.1 e) (am_rev bo),?_⟩
      intro t z m
      have empty : Origin Q z := by
        rcases m with ⟨_,zo⟩|⟨_,_,p,_,az⟩
        · exact fun u hit => s.2.1 u ((zo u).mp hit)
        exact (sc_origin (rw_motion_reflect s.1 access off p) az).mp
          (fun u hit => s.2.1 u ((ao u).mp hit))
      exact ⟨fun hit => (empty e (s.1 _ _ hit)).elim,fun hit => (s.2.1 t ((bo t).mp hit)).elim⟩
    exact hs_local_pull s am_unit h ha be
  have find : ∃ b, am_star Q e o a b := by
    rcases access ea with row|⟨H,J,h,ha⟩
    · exact ⟨o,.inl ⟨am_rev row,am_refl⟩⟩
    obtain ⟨b,be⟩ := h.2.1.2.1 e
    exact ⟨b,.inr ⟨H,J,h,ha,be⟩⟩
  obtain ⟨b,st⟩ := find
  have v := read st
  refine ⟨b,v.1,?_⟩
  intro c
  have iff' : am_star Q e o a c ↔ c=b :=
    ⟨fun h => hs_local_unique s (read h) v,fun eq => eq.symm ▸ st⟩
  exact ⟨iff',Iff.trans ⟨rev,rev⟩ iff',⟨fun h => hs_local_unique s h v,fun eq => eq.symm ▸ v⟩⟩

/-- Reversing the input points takes the adjoint of the recovered
    scalar. The two orders meet at e, without a chosen coordinate frame. -/
theorem hs_local_hermitian (s : hs_exact_local Q e o)
    (p : ap_value Q e o x y a) : ap_value Q e o y x b ↔ am_star Q e o a b := by
  obtain ⟨_,off,access,_,_⟩ := hs_exact_local_base s
  have sym {u v : X} : Q u v ↔ Q v u := ⟨s.1 _ _,s.1 _ _⟩
  have flip {c : X} (st : am_star Q e o a c) : ap_value Q e o y x c := by
    have ec : Aligned Q e c := by
      rcases st with ⟨_,co⟩|⟨H,J,h,_,ce⟩
      · exact am_along (hs_axis_zero s.2.1 e) (am_rev co)
      exact (h.2.1.2.2 ce e).mpr am_unit
    refine ⟨ec,?_⟩
    intro t z m
    rcases m with ⟨to',zo⟩|⟨H,J,h,et,xz⟩
    · exact ⟨fun hit => (s.2.1 y ((zo y).mp (s.1 _ _ hit))).elim,
        fun hit => (s.2.1 c ((to' c).mp (s.1 _ _ hit))).elim⟩
    have f := rw_motion_reflect s.1 access off h
    obtain ⟨u,uy⟩ := h.2.1.2.1 y
    obtain ⟨v,ve⟩ := h.2.1.2.1 e
    have m' : am_mul Q e o v y u :=
      .inr ⟨_,_,pmv_of (rb_shift_back (sc_swap s.1 f)),ve,uy⟩
    refine sym.trans ((f.2.2 xz uy).symm.trans ((p.2 m').trans ?_))
    rcases st with ⟨ao,co⟩|⟨A,B,q,ea,ce⟩
    · exact ⟨fun hit => (s.2.1 v ((ao v).mp hit)).elim,fun hit => (s.2.1 t ((co t).mp hit)).elim⟩
    obtain ⟨w,aw⟩ := h.1.1 a
    obtain ⟨d,td⟩ := q.1.1 t
    have eq := s.2.2.2.2.2.1 H J A B h q e t d a w (.inl rfl) et td ea aw
    subst d
    exact (f.2.2 aw ve).trans (((rw_motion_reflect s.1 access off q).2.2 td ce).symm.trans sym)
  refine ⟨?_,flip⟩
  intro u
  obtain ⟨c,_,read⟩ := hs_local_adjoint s p.1
  exact (read b).1.mpr (hs_local_unique s u (flip ((read c).1.mpr rfl)))

theorem hs_local_length (s : hs_exact_local Q e o) (x : X) :
    ∃ a, (∀ b, ap_value Q e o x x b ↔ b=a) ∧ am_star Q e o a a ∧ (a=o ↔ x=o) := by
  obtain ⟨a,_,read,_,zero⟩ := hs_local_pairing s x x
  have p := (read a).mpr rfl
  exact ⟨a,read,(hs_local_hermitian s p).mp p,zero rfl⟩

/-- A single shared contact of two distinct rows is precisely what
    promotes the local conditions to the full exchange test. -/
theorem hs_local_branch (s : hs_exact_local Q e o) :
    hs_exact_exchange Q e o ↔ ∃ x y t, Q x t ∧ Q y t ∧ x≠y := by
  have copy := s
  obtain ⟨_,zero,_,_,root,swap,G,g,oe⟩ := copy
  constructor
  · intro full
    obtain ⟨y,miss⟩ := (hs_exact_local_iff.mp full).2
    obtain ⟨v,vy⟩ := g.2.1 y
    have fan := (g.2.2 oe oe vy).mp ((hs_col_pivot zero).mpr (hs_col_blank zero v))
    rcases hs_col_read.mp fan with ⟨_,ey,_⟩|⟨t,et,_,yt⟩
    · exact (miss ey).elim
    exact ⟨e,y,t,et,yt,fun eq => miss (by subst y; exact am_unit)⟩
  rintro ⟨x,y,t,xt,yt,ne⟩
  apply hs_exact_local_iff.mpr
  refine ⟨s,?_⟩
  rcases hs_exact_local_decide s x with ex|miss
  · rcases hs_exact_local_decide s y with ey|miss
    · obtain ⟨_,_,p,px⟩ := ((hs_exact_local_base s).2.2.1 ex).resolve_left
        (fun row => zero t ((row t).mpr xt))
      have yx := (p.1.2.2 px y).mp (total_aligned_flip ey)
      have pin : DistinctAxis Q e := (hs_exact_exchange_joint zero root swap).1
      exact (ne (pin (rw_exact pin ey) (am_rev (ge_touch yx yt xt)))).elim
    exact ⟨y,miss⟩
  exact ⟨x,miss⟩

#print axioms hs_local_adjoint
#print axioms hs_local_hermitian
#print axioms hs_local_length
#print axioms hs_local_branch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
