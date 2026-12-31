/-
Every gauge algebra: examples.

* `su4`: the facts of the structure `Other` hold for SU(4), for all of its representations. The dimension, the cubic anomaly and the index are
  given by the usual formulas in the Dynkin labels.
* `the_standard_model_in_general`: three generations of the Standard Model with one scalar doublet satisfy all conditions of the general theorems and
  have 61 kinds of states. The number is therefore attained, also in the theorem on copies that agree only under the simple factors.
* `standard_model_meets_every`: the Standard Model meets the starting point of the general theorems with the least budget.
* `pati_salam_like`: SU(4) x SU(2) with (4,2) and two antiquartets satisfies the conditions as well and has 66 kinds of states. The general theorems
  thus compare the Standard Model with theories that exist.
-/
import EveryAlgebraAlike

set_option autoImplicit false

open scoped Classical

namespace Paper2

/-! ## SU(4) -/

namespace SU4

/-- Dimension of the representation with the Dynkin labels (a,b,c). -/
def dim (r : ℕ × ℕ × ℕ) : ℕ :=
  (r.1 + 1) * (r.2.1 + 1) * (r.2.2 + 1) * ((r.1 + r.2.1 + 2) * (r.2.1 + r.2.2 + 2)) * (r.1 + r.2.1 + r.2.2 + 3) / 12

/-- Cubic anomaly, 1 for the quartet. -/
def cubic (r : ℕ × ℕ × ℕ) : ℤ :=
  (((r.1 : ℤ) - r.2.2) * (r.1 + r.2.2 + 2) * (r.1 + 2 * r.2.1 + r.2.2 + 4) * dim r).tdiv 60

/-- Index, 1 for the quartet. -/
def index (r : ℕ × ℕ × ℕ) : ℕ :=
  dim r * (3 * r.1 ^ 2 + 4 * r.2.1 ^ 2 + 3 * r.2.2 ^ 2 + 4 * r.1 * r.2.1 + 2 * r.1 * r.2.2 + 4 * r.2.1 * r.2.2 + 12 * r.1 + 16 * r.2.1 + 12 * r.2.2) / 60

def conj (r : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (r.2.2, r.2.1, r.1)

/-- The formulas give the known values for the quartet, the sextet, the decuplet, the adjoint representation and one with 20 dimensions. -/
theorem values : (dim (1, 0, 0), cubic (1, 0, 0), index (1, 0, 0)) = (4, 1, 1) ∧ (dim (0, 1, 0), cubic (0, 1, 0), index (0, 1, 0)) = (6, 0, 2) ∧
    (dim (2, 0, 0), cubic (2, 0, 0), index (2, 0, 0)) = (10, 8, 6) ∧ (dim (1, 0, 1), cubic (1, 0, 1), index (1, 0, 1)) = (15, 0, 8) ∧
    (dim (1, 1, 0), cubic (1, 1, 0), index (1, 1, 0)) = (20, 7, 13) := by decide

theorem dim_conj (r : ℕ × ℕ × ℕ) : dim (conj r) = dim r := by
  obtain ⟨a, b, c⟩ := r
  simp only [dim, conj]
  congr 1
  ring

theorem cubic_conj (r : ℕ × ℕ × ℕ) : cubic (conj r) = -cubic r := by
  have h := dim_conj r
  unfold cubic
  rw [h, ← Int.neg_tdiv]
  obtain ⟨a, b, c⟩ := r
  simp only [conj]
  congr 1
  ring

theorem index_conj (r : ℕ × ℕ × ℕ) : index (conj r) = index r := by
  have h := dim_conj r
  unfold index
  rw [h]
  obtain ⟨a, b, c⟩ := r
  simp only [conj]
  congr 1
  ring

/-- A lower bound by the sum of the labels. -/
theorem le_dim (r : ℕ × ℕ × ℕ) (n : ℕ) (h : n ≤ r.1 + r.2.1 + r.2.2) : (n + 1) * (2 * n + 4) * (n + 3) / 12 ≤ dim r := by
  obtain ⟨a, b, c⟩ := r
  have h : n ≤ a + b + c := h
  refine Nat.div_le_div_right ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (by show n + 3 ≤ a + b + c + 3; omega)
  · show n + 1 ≤ (a + 1) * (b + 1) * (c + 1)
    have : (a + 1) * (b + 1) * (c + 1) = a + b + c + 1 + (a * b + a * c + b * c + a * b * c) := by ring
    omega
  · show 2 * n + 4 ≤ (a + b + 2) * (b + c + 2)
    have : (a + b + 2) * (b + c + 2) = 2 * (a + b + c) + 4 + (2 * b + (a + b) * (b + c)) := by ring
    omega

/-- The labels of a representation with at most 14 dimensions add to at most 2. -/
theorem labels_of_fourteen {r : ℕ × ℕ × ℕ} (h : dim r ≤ 14) : r.1 + r.2.1 + r.2.2 ≤ 2 := by
  by_contra hn
  have := le_dim r 3 (by omega)
  have e : (3 + 1) * (2 * 3 + 4) * (3 + 3) / 12 = 20 := by decide
  omega

/-- A statement on all representations with labels that add to at most 2. -/
theorem small_labels (P : ℕ × ℕ × ℕ → Prop) (h : ∀ a b c : Fin 3, P (a, b, c)) (r : ℕ × ℕ × ℕ) (hr : r.1 + r.2.1 + r.2.2 ≤ 2) : P r := by
  obtain ⟨a, b, c⟩ := r
  have hr : a + b + c ≤ 2 := hr
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩

end SU4

/-- **SU(4)** satisfies the facts listed in `Other`. -/
def su4 : Other where
  Rep := ℕ × ℕ × ℕ
  one := (0, 0, 0)
  conj := SU4.conj
  dim := SU4.dim
  cubic := SU4.cubic
  index := SU4.index
  pseudo := fun _ => False
  couples := fun r s t => (4 : ℤ) ∣ (r.1 + 2 * r.2.1 + 3 * r.2.2) + (s.1 + 2 * s.2.1 + 3 * s.2.2) + (t.1 + 2 * t.2.1 + 3 * t.2.2) ∧
    (t = (0, 0, 0) → s = SU4.conj r)
  size := 15
  conj_conj := fun _ => rfl
  conj_one := rfl
  dim_one := by decide
  dim_conj := SU4.dim_conj
  cubic_conj := SU4.cubic_conj
  index_conj := SU4.index_conj
  index_pos := fun r hr => by
    have h1 : 1 ≤ r.1 + r.2.1 + r.2.2 := by
      by_contra hn
      obtain ⟨a, b, c⟩ := r
      have hn : ¬ 1 ≤ a + b + c := hn
      obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      exact hr rfl
    have h4 : 4 ≤ SU4.dim r := SU4.le_dim r 1 h1
    rw [SU4.index]
    refine Nat.div_pos ?_ (by norm_num)
    refine le_trans (show 60 ≤ 4 * 15 by norm_num) (Nat.mul_le_mul h4 ?_)
    obtain ⟨a, b, c⟩ := r
    have h1 : 1 ≤ a + b + c := h1
    show 15 ≤ 3 * a ^ 2 + 4 * b ^ 2 + 3 * c ^ 2 + 4 * a * b + 2 * a * c + 4 * b * c + 12 * a + 16 * b + 12 * c
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · have : 1 ≤ c := by omega
        nlinarith
      · nlinarith [Nat.zero_le (b * c), Nat.zero_le (c ^ 2)]
    · nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c), Nat.zero_le (b ^ 2), Nat.zero_le (c ^ 2)]
  couples_one := fun _ _ h => h.2 rfl
  pseudo_one := fun h => h
  ten_le := by norm_num
  four_le := fun r hr => by
    refine SU4.le_dim r 1 ?_
    by_contra hn
    obtain ⟨a, b, c⟩ := r
    have hn : ¬ 1 ≤ a + b + c := hn
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    exact hr rfl
  complex_size := fun _ _ => le_rfl
  small := fun r hc h14 => by
    refine SU4.small_labels (fun r => SU4.conj r ≠ r → SU4.dim r ≤ 14 → (SU4.cubic r = 1 ∨ SU4.cubic r = -1) ∨
      (SU4.dim r = 10 ∧ (SU4.cubic r = 8 ∨ SU4.cubic r = -8))) (by decide) r (SU4.labels_of_fourteen h14) hc h14
  partner := fun r s hr hs h14 h0 => by
    have h1 := SU4.labels_of_fourteen (r := r) (by omega)
    have h2 := SU4.labels_of_fourteen (r := s) (by omega)
    revert hr hs h14 h0
    refine SU4.small_labels (fun r => SU4.conj r ≠ r → SU4.conj s ≠ s → SU4.dim r + SU4.dim s ≤ 14 → SU4.cubic r + SU4.cubic s = 0 → s = SU4.conj r)
      (fun a b c => ?_) r h1
    exact SU4.small_labels (fun s => SU4.conj ((a : ℕ), (b : ℕ), (c : ℕ)) ≠ ((a : ℕ), (b : ℕ), (c : ℕ)) → SU4.conj s ≠ s →
      SU4.dim ((a : ℕ), (b : ℕ), (c : ℕ)) + SU4.dim s ≤ 14 → SU4.cubic ((a : ℕ), (b : ℕ), (c : ℕ)) + SU4.cubic s = 0 →
      s = SU4.conj ((a : ℕ), (b : ℕ), (c : ℕ))) (by revert a b c; decide) s h2

/-! ## The Standard Model -/

/-- The simple factors of the Standard Model. -/
def standard : Bool → Alg
  | true => Alg.su3
  | false => Alg.su2

theorem standard_threeTwo : ThreeTwo standard true false := ⟨by decide, rfl, rfl, fun k => by cases k <;> simp⟩

variable {ι : Type}

/-- A field of the earlier files in the general setting. -/
def ofField (f : Field ι) : GField standard ι where
  rep := fun
    | true => ((f.p, f.q) : ℕ × ℕ)
    | false => (f.t : ℕ)
  y := f.y

theorem asField_ofField (f : Field ι) : asField true false (ofField f) = f := rfl

/-- The conditions on the anomalies are the same as in the earlier files. -/
theorem ThreeTwo.anomalyFree_of {I : Type} [Fintype I] {A : I → Alg} {i j : I} (h : ThreeTwo A i j) {X : Type} [Fintype X] {F : X → GField A ι}
    (hA : AnomalyFree fun x => asField i j (F x)) : GAnomalyFree F where
  cubic k := by
    rcases h.all k with rfl | rfl
    · rw [← hA.color]
      exact Finset.sum_congr rfl fun x _ => (h.cubic_eq _).symm
    · exact Finset.sum_eq_zero fun x _ => cubicAt_real (Alg.conj_su2 h.weak _)
  witten k hk := by
    have : k = j := (h.all k).resolve_left fun hki => by
      rw [hki, h.color] at hk
      exact Alg.noConfusion hk
    subst this
    rw [← Finset.sum_congr rfl fun x _ => h.doublets_eq (F x)]
    exact hA.witten
  mixed k l := by
    rcases h.all k with rfl | rfl
    · rw [← hA.gluons l]
      exact Finset.sum_congr rfl fun x _ => by rw [← h.gluon_eq]; rfl
    · rw [← hA.weak l]
      exact Finset.sum_congr rfl fun x _ => by rw [← h.doublets_eq]; rfl
  gravity l := by
    rw [← hA.gravity l]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.size_eq]; rfl
  charges k l m := by
    rw [← hA.charges k l m]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.size_eq]; rfl

/-- One generation with the hypercharges, in the general setting. -/
def aGeneration (a : Fin 5) : GField standard (Fin 1) := ofField (generation (fun _ => (1 : ℝ)) a)

theorem aGeneration_handed : GHanded (gcontent aGeneration) := by
  have hv : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨p, q, t, h⟩ := (generation_is_handed hv).2
  have e : content (generation fun _ : Fin 1 => (1 : ℝ)) = (gcontent aGeneration).map (asField true false) :=
    content_asField true false aGeneration
  rw [e] at h
  let c : ∀ k, (standard k).Rep := (ofField (⟨p, q, t, fun _ => 0⟩ : Field (Fin 1))).rep
  have h1 := standard_threeTwo.number_eq (gcontent aGeneration) c
  have h2 := standard_threeTwo.number_eq (gcontent aGeneration) (conjClass c)
  refine ⟨c, ?_⟩
  rw [← h1, ← h2]
  exact h

theorem aGeneration_turn : GOneTurn aGeneration := fun a b hab => by
  have hv : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  exact (generation_is_handed hv).1 a b ((standard_threeTwo.isConj_iff (aGeneration a) (aGeneration b)).2 hab)

theorem aGeneration_size : gsz (gcontent aGeneration) = 15 := by
  rw [← standard_threeTwo.components_eq]
  exact components_generation _

theorem higgs_real : gscalars {ofField higgs} = 4 := by
  have : gscalars {ofField higgs} = greal (ofField higgs) := by simp [gscalars]
  rw [this, ← standard_threeTwo.real_eq]
  exact four_of_doublet ⟨rfl, rfl, rfl⟩

/-- The doublet couples (3,2) to the antitriplet with the charge -4, and its conjugate couples it to the one with the charge 2. -/
theorem higgs_couples : GCouples (aGeneration 0) (aGeneration 1) (ofField higgs) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · cases k
    · exact ⟨(by decide : Even (1 + 0 + 1)), (by decide : (1 : ℕ) ≤ 0 + 1), (by decide : (0 : ℕ) ≤ 1 + 1), (by decide : (1 : ℕ) ≤ 1 + 0)⟩
    · exact ⟨by decide, fun _ => rfl⟩
  · show (1 : ℝ) + -4 * 1 + 3 = 0
    norm_num

/-- The labels of the fields of a generation. -/
theorem is_quark (x : Fin 5) : ((asField true false (aGeneration x)).Is 1 0 1 ↔ x = 0) ∧
    ((asField true false (aGeneration x)).Is 0 1 0 ↔ x = 1 ∨ x = 2) ∧ ¬ (asField true false (aGeneration x)).Is 0 1 1 ∧
    ¬ (asField true false (aGeneration x)).Is 1 0 0 := by
  fin_cases x <;> simp [aGeneration, asField_ofField, generation, Field.Is]

/-- One doublet gives mass to all quarks of N generations. -/
theorem higgs_gives_mass (N : ℕ) : Matched (fun x : Fin N × Fin 5 => asField true false (aGeneration x.2)) higgs.y 1 0 := by
  let F := fun x : Fin N × Fin 5 => asField true false (aGeneration x.2)
  let e : {x // (F x).Is 1 0 1} × Bool ≃ {x // (F x).Is 0 1 0} :=
    { toFun := fun r => ⟨(r.1.1.1, if r.2 then 1 else 2), (is_quark _).2.1.2 (by cases r.2 <;> simp)⟩
      invFun := fun s => (⟨(s.1.1, 0), (is_quark 0).1.2 rfl⟩, decide (s.1.2 = 1))
      left_inv := fun r => by
        obtain ⟨⟨⟨c, x⟩, hx⟩, b⟩ := r
        have : x = 0 := (is_quark x).1.1 hx
        subst this
        cases b <;> simp
      right_inv := fun s => by
        obtain ⟨⟨c, x⟩, hx⟩ := s
        rcases (is_quark x).2.1.1 hx with rfl | rfl <;> simp }
  refine ⟨inferInstance, inferInstance, e, 1, by rw [Matrix.det_one]; exact one_ne_zero, fun r s hrs i => ?_⟩
  have : r = s := by
    by_contra hne
    exact hrs (Matrix.one_apply_ne hne)
  subst this
  obtain ⟨⟨⟨c, x⟩, hx⟩, b⟩ := r
  have : x = 0 := (is_quark x).1.1 hx
  subst this
  cases b
  · show (1 : ℝ) + 2 * 1 + -3 = 0
    norm_num
  · show (1 : ℝ) + -4 * 1 + 3 = 0
    norm_num

/-- N generations with one doublet satisfy the conditions of `every_algebra_alike_with_masses`. -/
theorem generations_are_massive {N : ℕ} (hN : 0 < N) : NeededForMasses (gtogether fun _ : Fin N => aGeneration) {ofField higgs} where
  some := by
    refine ⟨(⟨0, hN⟩, 0), (⟨0, hN⟩, 1), ofField higgs, Multiset.mem_singleton_self _, ⟨true, ?_⟩, fun k hk => ?_, Or.inl higgs_couples⟩
    · intro h
      exact absurd (congrArg Prod.fst (show ((0, 1) : ℕ × ℕ) = (1, 0) from h)) (by decide)
    · cases k
      · exact absurd rfl hk
      · rfl
  all := by
    intro i j p q σ R hi hj hpq htypes hS hσ hR
    have ei : i = true := by cases i <;> simp [standard] at hi ⊢
    have ej : j = false := by cases j <;> simp [standard] at hj ⊢
    subst ei ej
    have eσ : σ = ofField higgs := by
      have h : σ ∈ ({ofField higgs} : Multiset (GField standard (Fin 1))) := by rw [hS]; exact Multiset.mem_cons_self _ _
      exact Multiset.mem_singleton.1 h
    subst eσ
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact higgs_gives_mass N
    · exact matched_of_empty _ (fun x => (is_quark x.2).2.2.1) (fun x => (is_quark x.2).2.2.2)

/-- **The Standard Model satisfies all conditions of the general theorems.** For three generations and one scalar doublet there are 61 kinds of states. -/
theorem the_standard_model_in_general : GAnomalyFree (gcopies 3 aGeneration) ∧ GOneTurn aGeneration ∧ GHanded (gcontent aGeneration) ∧
    GQuarkMass (gcontent aGeneration) {ofField higgs} ∧
    GAlike (fun _ : Fin 3 => aGeneration) ∧ GNoMass (gtogether fun _ : Fin 3 => aGeneration) ∧ NeededForMasses (gtogether fun _ : Fin 3 => aGeneration) {ofField higgs} ∧
    simpleSize standard + Fintype.card (Fin 1) + 3 * gsz (gcontent aGeneration) + gscalars {ofField higgs} = 61 := by
  refine ⟨standard_threeTwo.anomalyFree_of (generation_anomalies _ 3), aGeneration_turn, aGeneration_handed, ?_, fun _ _ _ => rfl,
    ⟨fun a b _ => aGeneration_turn a.2 b.2, fun a h => absurd h (aGeneration_turn a.2 a.2)⟩, generations_are_massive (by decide), ?_⟩
  · refine ⟨_, mem_gcontent.2 ⟨0, rfl⟩, _, mem_gcontent.2 ⟨1, rfl⟩, _, Multiset.mem_singleton_self _, ⟨true, ?_⟩, Or.inl higgs_couples⟩
    intro h
    exact absurd (congrArg Prod.fst (show ((0, 1) : ℕ × ℕ) = (1, 0) from h)) (by decide)
  · rw [standard_threeTwo.size, aGeneration_size, higgs_real]
    rfl

/-- **The starting point is met by the Standard Model,** also with the simple factors left open, and with the least budget. -/
theorem standard_model_meets_every {ε : ℝ} (pos : 0 < ε) (N : ℕ) :
    EveryStartingPoint (fun A : Finset (Fin (12 + 15 * N)) => ε * A.card) (ε * (12 + 15 * N)) ε N (12 + 15 * N) aGeneration standardForces theNumberI ∧
      GMatterChanges (gcontent aGeneration) := by
  obtain ⟨h, -⟩ := the_standard_model_meets_it pos N
  refine ⟨⟨pos, h.nothing, h.floor, h.distinguished, ?_, h.forces, h.protected_fields, fun a b hab => absurd hab (aGeneration_turn a b),
    standard_threeTwo.anomalyFree_of (generation_anomalies _ N)⟩, (every_matter _).1 aGeneration_handed⟩
  rw [standard_threeTwo.size, aGeneration_size, Fintype.card_fin]
  omega

/-! ## A theory with SU(4) -/

/-- SU(4) and SU(2). -/
def fourTwo : Bool → Alg
  | true => Alg.other su4
  | false => Alg.su2

/-- (4,2) and two antiquartets. -/
def quartets : Fin 3 → GField fourTwo Empty :=
  let f : ℕ × ℕ × ℕ → ℕ → GField fourTwo Empty := fun r t => ⟨fun | true => r | false => t, fun e => e.elim⟩
  ![f (1, 0, 0) 1, f (0, 0, 1) 0, f (0, 0, 1) 0]

theorem rest_fourTwo (f : GField fourTwo Empty) : f.rest true = (fourTwo false).dim (f.rep false) ∧ f.rest false = (fourTwo true).dim (f.rep true) :=
  ⟨GField.rest_only (by decide) fun k h1 h2 => by cases k <;> simp at h1 h2, GField.rest_only (by decide) fun k h1 h2 => by cases k <;> simp at h1 h2⟩

/-- **Another theory that meets the conditions.** Three copies of (4,2) and two antiquartets of SU(4) x SU(2) have no anomaly and no allowed mass, and the
simple factors distinguish them from their conjugates. There are 66 kinds of states. -/
theorem pati_salam_like : GAnomalyFree (gcopies 3 quartets) ∧ GOneTurn quartets ∧ GHanded (gcontent quartets) ∧
    simpleSize fourTwo + Fintype.card Empty + 3 * gsz (gcontent quartets) = 66 := by
  have s : ∀ {R : Type} [Semiring R] (w : GField fourTwo Empty → R), ∑ x, w (gcopies 3 quartets x) = 3 * (w (quartets 0) + w (quartets 1) + w (quartets 2)) := by
    intro R _ w
    rw [Fintype.sum_prod_type]
    simp only [gcopies, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three, nsmul_eq_mul]
    norm_num
  refine ⟨⟨fun k => ?_, fun k hk => ?_, fun _ e => e.elim, fun e => e.elim, fun e => e.elim⟩, fun a b hab => ?_, ?_, ?_⟩
  · rw [s (GField.cubicAt k)]
    cases k
    · rw [cubicAt_real rfl, cubicAt_real rfl, cubicAt_real rfl]
      rfl
    · simp only [GField.cubicAt, (rest_fourTwo _).1]
      show (3 : ℤ) * (SU4.cubic (1, 0, 0) * ((1 + 1 : ℕ) : ℤ) + SU4.cubic (0, 0, 1) * ((0 + 1 : ℕ) : ℤ) + SU4.cubic (0, 0, 1) * ((0 + 1 : ℕ) : ℤ)) = 0
      decide
  · cases k
    · rw [s (GField.indexAt false)]
      simp only [GField.indexAt, (rest_fourTwo _).2]
      show Even (3 * (weakIndex 1 * SU4.dim (1, 0, 0) + weakIndex 0 * SU4.dim (0, 0, 1) + weakIndex 0 * SU4.dim (0, 0, 1)))
      decide
    · exact Alg.noConfusion hk
  · have h := hab.1
    have ht : (quartets b).rep true = SU4.conj ((quartets a).rep true) := congrFun h true
    have hf : (quartets b).rep false = (quartets a).rep false := congrFun h false
    have ht : ((quartets b).rep true : ℕ × ℕ × ℕ) = SU4.conj ((quartets a).rep true) := ht
    have hf : ((quartets b).rep false : ℕ) = (quartets a).rep false := hf
    fin_cases a <;> fin_cases b <;> first
      | exact absurd (show ((1, 0, 0) : ℕ × ℕ × ℕ) = (0, 0, 1) from ht) (by decide)
      | exact absurd (show ((0, 0, 1) : ℕ × ℕ × ℕ) = (1, 0, 0) from ht) (by decide)
      | exact absurd (show (1 : ℕ) = 0 from hf) (by decide)
      | exact absurd (show (0 : ℕ) = 1 from hf) (by decide)
  · refine ⟨(quartets 0).rep, ?_⟩
    have h1 : 0 < classes (gcontent quartets) (quartets 0).rep := Multiset.countP_pos.2 ⟨quartets 0, mem_gcontent.2 ⟨0, rfl⟩, rfl⟩
    have h2 : classes (gcontent quartets) (conjClass (quartets 0).rep) = 0 := by
      refine Multiset.countP_eq_zero.2 fun f hf he => ?_
      obtain ⟨a, rfl⟩ := mem_gcontent.1 hf
      have ht : ((quartets a).rep true : ℕ × ℕ × ℕ) = (0, 0, 1) := congrFun he true
      have hf : @Eq ℕ ((quartets a).rep false) 1 := congrFun he false
      fin_cases a
      · exact absurd (show ((1, 0, 0) : ℕ × ℕ × ℕ) = (0, 0, 1) from ht) (by decide)
      · exact absurd (show (0 : ℕ) = 1 from hf) (by decide)
      · exact absurd (show (0 : ℕ) = 1 from hf) (by decide)
    omega
  · have hsize : simpleSize fourTwo = 18 := by
      rw [simpleSize, Fintype.sum_bool]
      rfl
    have hc : gsz (gcontent quartets) = 16 := by
      have : gsz (gcontent quartets) = ∑ a, (quartets a).comps := by
        rw [gsz, gcontent, Multiset.map_map]
        rfl
      rw [this, Fin.sum_univ_three, GField.comps_eq true, GField.comps_eq true, GField.comps_eq true, (rest_fourTwo _).1, (rest_fourTwo _).1,
        (rest_fourTwo _).1]
      show SU4.dim (1, 0, 0) * (1 + 1) + SU4.dim (0, 0, 1) * (0 + 1) + SU4.dim (0, 0, 1) * (0 + 1) = 16
      decide
    rw [hsize, hc]
    decide

end Paper2
