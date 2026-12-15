module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card

open Set
@[expose] public section

namespace DirectedLowRank

universe u
variable {V : Type u}

inductive Port
  | core | out | inp
  deriving DecidableEq

instance : Fintype Port := ⟨{.core, .out, .inp}, by intro p; cases p <;> decide⟩

abbrev Node (V : Type u) := V × Port
abbrev Digraph (V : Type u) := V → V → Bool
abbrev CutIn (S : Set V) := ↥S
abbrev CutOut (S : Set V) := ↥Sᶜ

def encode [DecidableEq V] (D : Digraph V) : Digraph (Node V)
  | (u, .core), (v, .out) | (u, .core), (v, .inp)
  | (u, .out), (v, .core) | (u, .inp), (v, .core) => decide (u = v)
  | (u, .out), (v, .inp) => D u v
  | (u, .inp), (v, .out) => D v u
  | _, _ => false

theorem encode_symmetric [DecidableEq V] (D : Digraph V) (u v : Node V) :
    encode D u v = encode D v u := by
  obtain ⟨u, p⟩ := u
  obtain ⟨v, q⟩ := v
  cases p <;> cases q <;> simp [encode, eq_comm]

theorem encode_loopless [DecidableEq V] (D : Digraph V) (u : Node V) :
    encode D u u = false := by
  obtain ⟨u, p⟩ := u
  cases p <;> rfl

def liftCut (S : Set V) : Set (Node V) := {u | u.1 ∈ S}

def restrictCut (U : Set (Node V)) : Set V := {v | (v, .core) ∈ U}

def sameFibre (H : Digraph (Node V)) (v : V) (w : Node V) : Prop :=
  (w.2 = .core ∧ w = (v, .core)) ∨
  (w.2 ≠ .core ∧ H (v, .core) w = true)

def coherent (H : Digraph (Node V)) (U : Set (Node V)) : Prop :=
  ∀ v w, sameFibre H v w → ((v, .core) ∈ U ↔ w ∈ U)

theorem sameFibre_encode [DecidableEq V] (D : Digraph V) (v : V) (w : Node V) :
    sameFibre (encode D) v w ↔ w.1 = v := by
  obtain ⟨w, p⟩ := w
  cases p <;> simp [sameFibre, encode, eq_comm]

theorem coherent_iff [DecidableEq V] (D : Digraph V) (U : Set (Node V)) :
    coherent (encode D) U ↔ U = liftCut (restrictCut U) := by
  constructor
  · intro h
    ext w
    exact (h w.1 w ((sameFibre_encode D w.1 w).2 rfl)).symm
  · intro h v w hw
    rw [sameFibre_encode] at hw
    have hv : (v, Port.core) ∈ U ↔ v ∈ restrictCut U := Iff.rfl
    have hwU : w ∈ U ↔ w.1 ∈ restrictCut U := by
      nth_rw 1 [h]
      rfl
    rw [hv, hwU, hw]

@[simp] theorem restrict_lift (S : Set V) : restrictCut (liftCut S) = S := rfl

def arcVia (H : Digraph (Node V)) (u v : V) : Prop :=
  ∃ a b : Node V, a.2 = .out ∧ b.2 = .inp ∧
    sameFibre H u a ∧ sameFibre H v b ∧ H a b = true

noncomputable def decode (H : Digraph (Node V)) : Digraph V := by
  classical
  exact fun u v => decide (arcVia H u v)

theorem decode_encode [DecidableEq V] (D : Digraph V) : decode (encode D) = D := by
  classical
  funext u v
  apply Bool.eq_iff_iff.mpr
  rw [decode, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,p⟩, ⟨b,q⟩, hp, hq, ha, hb, hab⟩
    simp only [sameFibre_encode] at ha hb
    simp only at hp hq ha hb
    subst p q a b
    exact hab
  · intro h
    exact ⟨(u, .out), (v, .inp), rfl, rfl,
      (sameFibre_encode D u _).2 rfl, (sameFibre_encode D v _).2 rfl, h⟩

abbrev PairType := Bool × Bool × Bool × Bool

def atom (D : Digraph V) (u v : V) : PairType :=
  (D u u, D v v, D u v, D v u)

def rowProfile (D : Digraph V) (S : Set V) (u : CutIn S) : CutOut S → PairType :=
  fun v => atom D u v

def colProfile (D : Digraph V) (S : Set V) (v : CutOut S) : CutIn S → PairType :=
  fun u => atom D u v

noncomputable def diversity (D : Digraph V) (S : Set V) : ℕ :=
  (Set.range (rowProfile D S)).ncard + (Set.range (colProfile D S)).ncard

noncomputable def cutMatrix (H : Digraph V) (S : Set V) :
    Matrix (CutIn S) (CutOut S) (ZMod 2) :=
  fun u v => if H u v then 1 else 0

noncomputable def cutRank [Fintype V] (H : Digraph V) (S : Set V) : ℕ := by
  classical
  exact (cutMatrix H S).rank

private theorem rank_le_distinct_rows {I J : Type u} [Fintype I] [Fintype J]
    (M : Matrix I J (ZMod 2)) : M.rank ≤ (Set.range (fun i => M i)).ncard := by
  classical
  let R := Set.range (fun i => M i)
  let f : I → R := fun i => ⟨M i, ⟨i, rfl⟩⟩
  let A : Matrix I R (ZMod 2) := fun i r => if f i = r then 1 else 0
  let B : Matrix R J (ZMod 2) := fun r j => r.val j
  have hM : M = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    simp [A, B, f, eq_comm]
  calc
    M.rank = (A * B).rank := congrArg Matrix.rank hM
    _ ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card R := Matrix.rank_le_card_width _
    _ = R.ncard := Set.fintypeCard_eq_ncard _

private noncomputable def outRow (S : Set V) (r : CutOut S → PairType) :
    CutOut (liftCut S) → ZMod 2 :=
  fun w => if w.val.2 = .inp then
    if (r ⟨w.val.1, w.property⟩).2.2.1 then 1 else 0 else 0

private noncomputable def inRow (S : Set V) (r : CutOut S → PairType) :
    CutOut (liftCut S) → ZMod 2 :=
  fun w => if w.val.2 = .out then
    if (r ⟨w.val.1, w.property⟩).2.2.2 then 1 else 0 else 0

theorem cutRank_bounded [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Set V) : cutRank (encode D) (liftCut S) ≤ 1 + 2 * diversity D S := by
  classical
  let M := cutMatrix (encode D) (liftCut S)
  let P := Set.range (rowProfile D S)
  let X := outRow S '' P
  let Y := inRow S '' P
  have hrows : Set.range (fun i => M i) ⊆ insert 0 (X ∪ Y) := by
    rintro r ⟨⟨⟨u,p⟩, hu⟩, rfl⟩
    have hsep (w : CutOut (liftCut S)) : u ≠ w.val.1 :=
      fun h => w.property (show w.val.1 ∈ S from h ▸ (hu : u ∈ S))
    let a : CutIn S := ⟨u, hu⟩
    cases p with
    | core =>
      left
      funext w
      obtain ⟨⟨v,q⟩, hv⟩ := w
      have h := hsep ⟨(v,q),hv⟩
      cases q <;> simp [M, cutMatrix, encode, h]
    | out =>
      right; left
      refine ⟨rowProfile D S a, ⟨a,rfl⟩, ?_⟩
      funext w
      obtain ⟨⟨v,q⟩, hv⟩ := w
      have h := hsep ⟨(v,q),hv⟩
      cases q <;> simp [outRow, rowProfile, atom, M, cutMatrix, encode, a, h]; rfl
    | inp =>
      right; right
      refine ⟨rowProfile D S a, ⟨a,rfl⟩, ?_⟩
      funext w
      obtain ⟨⟨v,q⟩, hv⟩ := w
      have h := hsep ⟨(v,q),hv⟩
      cases q <;> simp [inRow, rowProfile, atom, M, cutMatrix, encode, a, h]; rfl
  have hx : X.ncard ≤ P.ncard := Set.ncard_image_le
  have hy : Y.ncard ≤ P.ncard := Set.ncard_image_le
  have hi := Set.ncard_le_ncard hrows
  have hu := Set.ncard_union_le X Y
  have ht := Set.ncard_insert_le (0 : CutOut (liftCut S) → ZMod 2) (X ∪ Y)
  have hr := rank_le_distinct_rows M
  change M.rank ≤ _
  unfold diversity
  change M.rank ≤ 1 + 2 * (P.ncard + _)
  omega


-- A bound on distinct profiles is a first-order abbreviation: no tuple of
-- k+1 vertices has pairwise different profiles.
theorem ncard_range_iff_no_distinct {I B : Type u} [Fintype I] (f : I → B) (k : ℕ) :
    (Set.range f).ncard ≤ k ↔ ¬ ∃ g : Fin (k+1) → I, Function.Injective (f ∘ g) := by
  classical
  let R := Set.range f
  have hcard : Fintype.card R = R.ncard := Set.fintypeCard_eq_ncard _
  change R.ncard ≤ k ↔ _
  constructor
  · rintro h ⟨g,hg⟩
    let j : Fin (k+1) → R := fun i => ⟨f (g i), g i, rfl⟩
    have hj : Function.Injective j := fun _ _ eq => hg (congrArg Subtype.val eq)
    have hn := Fintype.card_le_of_injective j hj
    rw [Fintype.card_fin, hcard] at hn
    omega
  · intro h
    by_contra! hk
    let j : Fin (k+1) → R := (Fintype.equivFin R).symm ∘ Fin.castLE (by omega)
    have hj : Function.Injective j :=
      (Fintype.equivFin R).symm.injective.comp (Fin.castLE_injective _)
    let g : Fin (k+1) → I := fun i => (j i).property.choose
    have hg (i) : f (g i) = (j i).val := (j i).property.choose_spec
    apply h
    refine ⟨g, fun a b eq => hj (Subtype.ext ?_)⟩
    simpa only [Function.comp_apply, hg] using eq

def foBound (D : Digraph V) (S : Set V) (k : ℕ) : Prop :=
  ∃ r c : Fin (k+1), r.val + c.val ≤ k ∧
    (¬ ∃ g : Fin (r.val+1) → CutIn S, Function.Injective (rowProfile D S ∘ g)) ∧
    (¬ ∃ g : Fin (c.val+1) → CutOut S, Function.Injective (colProfile D S ∘ g))

theorem foBound_iff [Fintype V] (D : Digraph V) (S : Set V) (k : ℕ) :
    foBound D S k ↔ diversity D S ≤ k := by
  classical
  unfold foBound diversity
  simp only [← ncard_range_iff_no_distinct]
  constructor
  · rintro ⟨r, c, h, hr, hc⟩
    omega
  · intro h
    let r := (Set.range (rowProfile D S)).ncard
    let c := (Set.range (colProfile D S)).ncard
    change r + c ≤ k at h
    have hr : r < k + 1 := by omega
    have hc : c < k + 1 := by omega
    exact ⟨⟨r, hr⟩, ⟨c, hc⟩, h, le_rfl, le_rfl⟩

inductive Source
  | eq (x y : Nat)
  | edge (x y : Nat)
  | mem (x a : Nat)
  | neg (p : Source)
  | conj (p q : Source)
  | exV (x : Nat) (p : Source)
  | exS (a k : Nat) (p : Source)

-- Vertex variables are relativized to the core; coh and guard are FO
-- abbreviations, not extra monadic quantifiers.
inductive Target
  | eqCore (x y : Nat)
  | arcCore (x y : Nat)
  | memCore (x a : Nat)
  | neg (p : Target)
  | conj (p q : Target)
  | exCore (x : Nat) (p : Target)
  | exRank (a k : Nat) (p : Target)
  | coh (a : Nat)
  | guard (a k : Nat)

noncomputable def Source.eval (D : Digraph V) (v : Nat → V) (s : Nat → Set V) :
    Source → Prop
  | .eq x y => v x = v y
  | .edge x y => D (v x) (v y) = true
  | .mem x a => v x ∈ s a
  | .neg p => ¬ p.eval D v s
  | .conj p q => p.eval D v s ∧ q.eval D v s
  | .exV x p => ∃ w, p.eval D (Function.update v x w) s
  | .exS a k p => ∃ S, diversity D S ≤ k ∧ p.eval D v (Function.update s a S)

noncomputable def Target.eval [Fintype V]
    (H : Digraph (Node V)) (v : Nat → V) (s : Nat → Set (Node V)) : Target → Prop
  | .eqCore x y => (v x, Port.core) = (v y, Port.core)
  | .arcCore x y => arcVia H (v x) (v y)
  | .memCore x a => (v x, Port.core) ∈ s a
  | .neg p => ¬ p.eval H v s
  | .conj p q => p.eval H v s ∧ q.eval H v s
  | .exCore x p => ∃ w, p.eval H (Function.update v x w) s
  | .exRank a k p => ∃ U, cutRank H U ≤ k ∧ p.eval H v (Function.update s a U)
  | .coh a => coherent H (s a)
  | .guard a k => foBound (decode H) (restrictCut (s a)) k

def compile : Source → Target
  | .eq x y => .eqCore x y
  | .edge x y => .arcCore x y
  | .mem x a => .memCore x a
  | .neg p => .neg (compile p)
  | .conj p q => .conj (compile p) (compile q)
  | .exV x p => .exCore x (compile p)
  | .exS a k p => .exRank a (1+2*k) (.conj (.coh a) (.conj (.guard a k) (compile p)))

private theorem lift_update (s : Nat → Set V) (a : Nat) (S : Set V) :
    (fun i => liftCut (Function.update s a S i)) =
      Function.update (fun i => liftCut (s i)) a (liftCut S) := by
  funext i
  by_cases h : i = a
  · subst i; simp
  · simp [Function.update_of_ne h]

theorem compile_correct [Fintype V] [DecidableEq V] (D : Digraph V)
    (p : Source) (v : Nat → V) (s : Nat → Set V) :
    (compile p).eval (encode D) v (fun i => liftCut (s i)) ↔ p.eval D v s := by
  classical
  induction p generalizing v s with
  | eq x y => simp [compile, Target.eval, Source.eval]
  | edge x y =>
    change arcVia (encode D) (v x) (v y) ↔ D (v x) (v y) = true
    have h : decode (encode D) (v x) (v y) = true ↔ D (v x) (v y) = true := by
      rw [decode_encode]
    simpa only [decode, decide_eq_true_eq] using h
  | mem x a => rfl
  | neg p ih => simp only [compile, Target.eval, Source.eval, ih]
  | conj p q ihp ihq => simp only [compile, Target.eval, Source.eval, ihp, ihq]
  | exV x p ih => simp only [compile, Target.eval, Source.eval, ih]
  | exS a k p ih =>
    simp only [compile, Target.eval, Source.eval, Function.update_self, decode_encode, foBound_iff]
    constructor
    · rintro ⟨U, _, hc, hg, hp⟩
      refine ⟨restrictCut U, hg, (ih _ _).mp ?_⟩
      rw [lift_update, ← (coherent_iff D U).mp hc]
      exact hp
    · rintro ⟨S, h, hp⟩
      refine ⟨liftCut S, (cutRank_bounded D S).trans (by omega), ?_, ?_, ?_⟩
      · exact (coherent_iff D _).mpr rfl
      · exact h
      · rw [← lift_update]
        exact (ih _ _).mpr hp


end DirectedLowRank
#print axioms DirectedLowRank.encode_symmetric
#print axioms DirectedLowRank.encode_loopless
#print axioms DirectedLowRank.decode_encode
#print axioms DirectedLowRank.coherent_iff
#print axioms DirectedLowRank.cutRank_bounded
#print axioms DirectedLowRank.foBound_iff
#print axioms DirectedLowRank.compile_correct
