import NativeBasisCriteria

/-! At an origin the cross term and its norm are the unit. Thus the
spread is the inverse of the second diagonal form. Equality of either
observable label tests equality of self-pairings wherever both readings exist. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Plus Pairing Inverse)
open PencilMoves (signed_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {A : X → X → X → Prop}
variable {e f i o x y b c q r t u : X}
variable (p : Seed.ReciprocalPanel Q e f i) (ho : Origin Q o)
include p ho

theorem origin_spread (m : Metric Q e f true o x q t) :
    ∃ d, SignedForm Q e f true x x d ∧ Inverse Q e f d t := by
  obtain ⟨_,l,k,s⟩ := p.toPanel
  have rays := l.full_rays k s
  have first (v : X) : SignedForm Q e f true o v e :=
    ⟨o,p.zero_pair ho v,l.plus_zero (.inl rfl) ho⟩
  obtain ⟨_,⟨_,do',_,dx,mul⟩,_,inv,_,ox,_,star,_,norm,div,_⟩ := m
  obtain rfl := l.form_unique k s do' (first o)
  obtain rfl := rays.single mul (l.one_times (signed_axis dx))
  obtain rfl := l.form_unique k s ox (first x)
  obtain rfl := k.functional l.grid k.origin l.make star (l.conj_unit k)
  obtain rfl := rays.single norm (l.one_times (.inl rfl))
  have eq := rays.single div (l.one_times (by obtain ⟨_,_,_,g,_⟩ := inv; exact g.2.1))
  exact ⟨_,dx,eq.symm ▸ inv⟩

theorem spread_radius (mx : Metric Q e f true o x q t) (my : Metric Q e f true o y r u) :
    t=u ↔ ∃ v, Pairing Q e f x x v ∧ Pairing Q e f y y v := by
  obtain ⟨_,l,k,s⟩ := p.toPanel
  have rays := l.full_rays k s
  obtain ⟨_,⟨_,xx,sx⟩,tx⟩ := origin_spread p ho mx
  obtain ⟨_,⟨_,yy,sy⟩,uy⟩ := origin_spread p ho my
  change Plus Q e f e _ _ at sx sy
  obtain ⟨nd,nt⟩ := l.factors_nonzero k s tx (l.unit_from_reflection k)
  constructor
  · rintro rfl
    obtain rfl := cancel_factor rays nt (p.drawing_comm tx) (p.drawing_comm uy)
    exact ⟨_,xx,l.cancel ho sy sx ▸ yy⟩
  · rintro ⟨_,hx,hy⟩
    obtain rfl := (l.pairing_unique k s xx hx).trans (l.pairing_unique k s hy yy).symm
    obtain rfl := l.single ho sx sy
    exact cancel_factor rays nd tx uy

theorem reading_radius (a : Flow.Channel Q e A) (ax : A o x b) (ay : A o y c) :
    b=c ↔ ∃ t, Pairing Q e f x x t ∧ Pairing Q e f y y t := by
  rcases a with quad|spr
  · obtain ⟨_,mx⟩ := (p.quadrance_iff _ _ _ _).mp ((quad _ _ _).mp ax)
    obtain ⟨_,my⟩ := (p.quadrance_iff _ _ _ _).mp ((quad _ _ _).mp ay)
    have cx := p.moves.metric_complement p.reflection mx
    have cy := p.moves.metric_complement p.reflection my
    apply Iff.trans _ (spread_radius p ho mx my)
    exact ⟨fun eq => p.moves.cancel ho (eq ▸ cx) cy,
      fun eq => p.moves.cancel ho (eq ▸ p.moves.commute ho cx) (p.moves.commute ho cy)⟩
  · obtain ⟨_,mx⟩ := (p.spread_iff _ _ _ _).mp ((spr _ _ _).mp ax)
    obtain ⟨_,my⟩ := (p.spread_iff _ _ _ _).mp ((spr _ _ _).mp ay)
    exact spread_radius p ho mx my

theorem same_radius (a : Flow.Channel Q e A) (x y : X)
    (lx : ∃ b, A o x b) (ly : ∃ b, A o y b) :
    (∃ b, A o x b ∧ A o y b) ↔ ∃ t, Pairing Q e f x x t ∧ Pairing Q e f y y t := by
  constructor
  · rintro ⟨_,ax,ay⟩
    exact (reading_radius p ho a ax ay).mp rfl
  · intro pairs
    obtain ⟨_,ax⟩ := lx
    obtain ⟨_,ay⟩ := ly
    exact ⟨_,(reading_radius p ho a ax ay).mpr pairs ▸ ax,ay⟩

#print axioms origin_spread
#print axioms spread_radius
#print axioms reading_radius
#print axioms same_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
