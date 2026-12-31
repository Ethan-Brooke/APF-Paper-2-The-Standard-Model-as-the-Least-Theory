/-
Every gauge algebra: scalar fields with few components.

If all scalar fields together have at most three real components and one of them couples to a quark, the content has at least 18 components
(`eighteen_of_small`). Such a scalar field is trivial under all simple factors, or a triplet of one factor SU(2). Of a coupling only the
following is used: if the scalar field is trivial under a factor, the two fermion fields are conjugate under it, and the spins of SU(2) satisfy the
triangle rule.
-/
import EveryAlgebraBounds

set_option autoImplicit false

open scoped Classical

namespace Paper2

namespace Alg

theorem couples_one {a : Alg} {r s : a.Rep} (h : a.couples r s a.one) : s = a.conj r := by
  cases a with
  | su3 => exact h.2 rfl
  | su2 =>
    have key : ∀ r s : ℕ, Even (r + s + 0) ∧ r ≤ s + 0 ∧ s ≤ r + 0 ∧ 0 ≤ r + s → s = r := fun r s h => by omega
    exact key r s h
  | other S => exact S.couples_one r s h

theorem not_pseudo_one (a : Alg) : ¬ a.pseudo a.one := by
  cases a with
  | su3 => exact fun h => h
  | su2 => exact fun h : Odd (0 : ℕ) => absurd h (by decide)
  | other S => exact S.pseudo_one

theorem pseudo_su2 {a : Alg} (h : a = su2) (r : a.Rep) : a.pseudo r ↔ Odd (a.spin r) := by subst h; exact Iff.rfl

theorem not_pseudo_su3 {a : Alg} (h : a = su3) (r : a.Rep) : ¬ a.pseudo r := by subst h; exact fun h => h

theorem couples_su2 {a : Alg} (h : a = su2) {r s t : a.Rep} (hc : a.couples r s t) :
    Even (a.spin r + a.spin s + a.spin t) ∧ a.spin r ≤ a.spin s + a.spin t ∧ a.spin s ≤ a.spin r + a.spin t := by
  subst h; exact ⟨hc.1, hc.2.1, hc.2.2.1⟩

theorem couples_su3 {a : Alg} (h : a = su3) {r s t : a.Rep} (hc : a.couples r s t) :
    (3 : ℤ) ∣ (((a.pq r).1 : ℤ) - (a.pq r).2) + (((a.pq s).1 : ℤ) - (a.pq s).2) + (((a.pq t).1 : ℤ) - (a.pq t).2) := by
  subst h; exact hc.1

theorem three_le_size (a : Alg) : 3 ≤ a.size := by
  cases a with
  | su3 => show 3 ≤ 8; decide
  | su2 => exact le_rfl
  | other S => exact le_trans (by norm_num) S.ten_le

/-- With fewer than 8 generators a simple algebra is SU(2). -/
theorem su2_of_size {a : Alg} (h : a.size < 8) : a = su2 := by
  cases a with
  | su3 => exact absurd h (by show ¬ (8 < 8); decide)
  | su2 => rfl
  | other S => have := S.ten_le; exact absurd h (by show ¬ (S.size < 8); omega)

/-- A simple algebra with complex representations and fewer than 15 generators is SU(3). -/
theorem su3_of_complex {a : Alg} {r : a.Rep} (hr : a.conj r ≠ r) (h : a.size < 15) : a = su3 := by
  cases a with
  | su3 => rfl
  | su2 => exact absurd rfl hr
  | other S => have := S.complex_size r hr; exact absurd h (by show ¬ (S.size < 15); omega)

/-- A complex representation of at most 4 dimensions has 3 or 4, and its cubic anomaly is 1 or -1. With 3 dimensions the algebra is
SU(3). -/
theorem small_complex {a : Alg} {r : a.Rep} (hr : a.conj r ≠ r) (h : a.dim r ≤ 4) :
    (a.cubic r = 1 ∨ a.cubic r = -1) ∧ (a.dim r = 3 → a = su3) := by
  cases a with
  | su2 => exact absurd rfl hr
  | other S =>
    have hne : r ≠ S.one := fun h => hr (by rw [h]; exact S.conj_one)
    have h4 := S.four_le r hne
    refine ⟨?_, fun h3 => ?_⟩
    · rcases S.small r hr (by have : S.dim r ≤ 4 := h; omega) with h' | ⟨h', -⟩
      · exact h'
      · have : S.dim r ≤ 4 := h; omega
    · have : S.dim r = 3 := h3; omega
  | su3 =>
    refine ⟨?_, fun _ => rfl⟩
    obtain ⟨p, q⟩ := (r : ℕ × ℕ)
    have h : colorDim p q ≤ 4 := h
    have h1 := le_colorDim p q
    have hs : p + q ≤ 1 := by
      by_contra hn
      have h2 : 6 ≤ (p + q + 1) * (p + q + 2) / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith
      omega
    have hpq : p ≠ q := fun h => hr (by subst h; rfl)
    show colorCubic p q = 1 ∨ colorCubic p q = -1
    have : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem index_pos {a : Alg} {r : a.Rep} (h : r ≠ a.one) : 0 < a.index r := by
  cases a with
  | other S => exact S.index_pos r h
  | su2 =>
    have key : ∀ t : ℕ, t ≠ 0 → 0 < weakIndex t := fun t ht => by
      rw [weakIndex]
      refine Nat.div_pos ?_ (by norm_num)
      have : 1 ≤ t := Nat.pos_of_ne_zero ht
      calc 6 = 1 * 2 * 3 := by norm_num
        _ ≤ t * (t + 1) * (t + 2) := Nat.mul_le_mul (Nat.mul_le_mul this (by omega)) (by omega)
    exact key r h
  | su3 =>
    obtain ⟨p, q⟩ := (r : ℕ × ℕ)
    have hs : 1 ≤ p + q := by
      by_contra hn
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact h rfl
    show 0 < colorIndex p q
    rw [colorIndex]
    refine Nat.div_pos ?_ (by norm_num)
    have h1 : 3 ≤ colorDim p q := by
      refine le_trans ?_ (le_colorDim p q)
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
    have h2 : 4 ≤ p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have : 1 ≤ q := by omega
        nlinarith
      · nlinarith [Nat.zero_le (p * q), Nat.zero_le (q ^ 2)]
    calc 12 = 3 * 4 := by norm_num
      _ ≤ _ := Nat.mul_le_mul h1 h2

end Alg

variable {I ι κ : Type} [Fintype I] {A : I → Alg}

/-! ## Scalar fields -/

/-- What an invariant coupling of three fields requires: the condition `couples` for every simple factor, and charges that add to zero. An invariant coupling
satisfies it. The converse does not hold in general, so that the bounds below hold for a class of theories that is at least as large. -/
def GCouples (f g σ : GField A ι) : Prop := (∀ i, (A i).couples (f.rep i) (g.rep i) (σ.rep i)) ∧ ∀ k, f.y k + g.y k + σ.y k = 0

/-- A self-conjugate representation is pseudoreal if an odd number of its factors is. -/
def GField.Pseudo (f : GField A ι) : Prop := Odd (Finset.univ.filter fun i => (A i).pseudo (f.rep i)).card

/-- The number of real components of a scalar field. -/
noncomputable def greal (σ : GField A ι) : ℕ := if GConj σ σ ∧ ¬ σ.Pseudo then σ.comps else 2 * σ.comps

noncomputable def gscalars (S : Multiset (GField A ι)) : ℕ := (S.map greal).sum

/-- **A quark couples to a scalar field.** A field of the content with a complex representation of a simple factor, a second field of the
content and a scalar field or its conjugate satisfy the necessary condition for an invariant coupling. -/
def GQuarkMass (M S : Multiset (GField A ι)) : Prop :=
  ∃ f ∈ M, ∃ g ∈ M, ∃ σ ∈ S, (∃ i, (A i).conj (f.rep i) ≠ f.rep i) ∧ (GCouples f g σ ∨ GCouples f g σ.conj)

theorem greal_pos (σ : GField A ι) : 1 ≤ greal σ := by
  have := σ.one_le_comps
  unfold greal
  split_ifs <;> omega

theorem greal_le {σ : GField A ι} {S : Multiset (GField A ι)} (h : σ ∈ S) : greal σ ≤ gscalars S :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ h)

theorem dim_le_comps (i : I) (f : GField A ι) : (A i).dim (f.rep i) ≤ f.comps := by
  rw [f.comps_eq i]
  exact Nat.le_mul_of_pos_right _ (f.one_le_rest i)

/-- A scalar field with at most three real components is trivial under all simple factors, or a triplet of one factor SU(2). -/
theorem small_shape {σ : GField A ι} (h : greal σ ≤ 3) :
    (∀ j, σ.rep j = (A j).one) ∨ ∃ j, A j = Alg.su2 ∧ (A j).spin (σ.rep j) = 2 ∧ ∀ k, k ≠ j → σ.rep k = (A k).one := by
  have hc : σ.comps ≤ 3 := by
    unfold greal at h
    split_ifs at h <;> omega
  by_cases hall : ∀ j, σ.rep j = (A j).one
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hd := dim_le_comps j σ
  have hr := σ.one_le_rest j
  have he := σ.comps_eq j
  have hrest : σ.rest j = 1 := by
    have : 2 ≤ (A j).dim (σ.rep j) := by
      by_contra hn
      have := (A j).one_le_dim (σ.rep j)
      exact hj (Alg.eq_one_of_dim (by omega))
    have : 2 * σ.rest j ≤ σ.comps := by rw [he]; exact Nat.mul_le_mul_right _ this
    omega
  have others := GField.rest_one hrest
  rw [hrest, mul_one] at he
  have key : ∀ (a : Alg) (r : a.Rep), r ≠ a.one → a.dim r ≤ 3 → (a = Alg.su2 ∧ (a.spin r = 1 ∨ a.spin r = 2)) ∨ (a.conj r ≠ r ∧ a.dim r = 3) := by
    intro a r hr h3
    rcases a.dim_cases r with h' | ⟨h1, h2, h3⟩ | h'
    · exact absurd h' hr
    · exact Or.inl ⟨h1, by omega⟩
    · cases a with
      | su2 =>
        have : (Alg.su2.spin r) + 1 = Alg.su2.dim r := rfl
        exact Or.inl ⟨rfl, by omega⟩
      | other S => have := S.four_le r hr; exact absurd h3 (by show ¬ (S.dim r ≤ 3); omega)
      | su3 =>
        refine Or.inr ⟨?_, by omega⟩
        obtain ⟨p, q⟩ := (r : ℕ × ℕ)
        intro hc
        have hpq : q = p := congrArg Prod.fst hc
        subst hpq
        have h3 : colorDim q q ≤ 3 := h3
        have h1 := le_colorDim q q
        have hq : q ≠ 0 := fun h => hr (by subst h; rfl)
        have h2 : 6 ≤ (q + q + 1) * (q + q + 2) / 2 := by
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          have : 1 ≤ q := Nat.pos_of_ne_zero hq
          nlinarith
        omega
  rcases key (A j) (σ.rep j) hj (by omega) with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
  · -- a doublet is pseudoreal and has four real components
    exfalso
    have hp : σ.Pseudo := by
      have : (Finset.univ.filter fun i => (A i).pseudo (σ.rep i)) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          rw [others k hne] at hk
          exact Alg.not_pseudo_one _ hk
        · rintro rfl
          rw [Alg.pseudo_su2 h1, h2]
          decide
      rw [GField.Pseudo, this]
      exact ⟨0, rfl⟩
    rw [greal, if_neg fun h => h.2 hp, he, Alg.dim_su2 h1, h2] at h
    omega
  · exact ⟨j, h1, h2, others⟩
  · exfalso
    rw [greal, if_neg fun h => h1 (congrFun h.1.1 j).symm, he, h2] at h
    omega

/-- **Small scalar fields need many fermions.** If all scalar fields together have at most three real components and one of them couples to
a quark, the content has at least 18 components. -/
theorem eighteen_of_small {M S : Multiset (GField A ι)} (hcub : Cubic M) (hh : GHanded M) (hq : GQuarkMass M S) (h3 : gscalars S ≤ 3) :
    18 ≤ gsz M := by
  obtain ⟨f, hf, g, hg, σ, hσ, ⟨i, hi⟩, hc⟩ := hq
  have shape := small_shape ((greal_le hσ).trans h3)
  -- the same holds for the conjugate scalar field
  obtain ⟨τ, hτ, hcτ⟩ : ∃ τ : GField A ι, ((∀ j, τ.rep j = (A j).one) ∨ ∃ j, A j = Alg.su2 ∧ (A j).spin (τ.rep j) = 2 ∧ ∀ k, k ≠ j → τ.rep k = (A k).one) ∧
      GCouples f g τ := by
    rcases hc with hc | hc
    · exact ⟨σ, shape, hc⟩
    · refine ⟨σ.conj, ?_, hc⟩
      rcases shape with h | ⟨j, h1, h2, h4⟩
      · exact Or.inl fun j => by show (A j).conj (σ.rep j) = _; rw [h j, Alg.conj_one]
      · exact Or.inr ⟨j, h1, by show (A j).spin ((A j).conj (σ.rep j)) = 2; rw [Alg.conj_su2 h1, h2],
          fun k hk => by show (A k).conj (σ.rep k) = _; rw [h4 k hk, Alg.conj_one]⟩
  have hconj : ∀ k, τ.rep k = (A k).one → g.rep k = (A k).conj (f.rep k) := fun k hk => by
    have := hcτ.1 k
    rw [hk] at this
    exact Alg.couples_one this
  have hi1 : τ.rep i = (A i).one := by
    rcases hτ with h | ⟨j, h1, -, h4⟩
    · exact h i
    · exact h4 i fun h => by subst h; exact hi (Alg.conj_su2 h1 _)
  have hgi := hconj i hi1
  have hgc : (A i).conj (g.rep i) ≠ g.rep i := by
    rw [hgi, Alg.conj_conj]
    exact fun h => hi h.symm
  have hfg : g ≠ f := fun h => hi (by rw [← hgi, h])
  obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hf
  have hg' : g ∈ M' := (Multiset.mem_cons.1 hg).resolve_left hfg
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hg'
  rw [gsz_cons, gsz_cons]
  have hf3 := (Alg.three_le_of_complex hi).trans (dim_le_comps i f)
  have hg3 := (Alg.three_le_of_complex hgc).trans (dim_le_comps i g)
  -- if the two fields are conjugate, the rest has 12 components
  have paired : g.rep = conjClass f.rep → 18 ≤ f.comps + (g.comps + gsz R) := fun hp => by
    have := gtwelve (M := R) (fun k => by
      have := hcub k
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, cubicAt_conj hp] at this
      linarith) (ghanded_of_pair hp hh)
    omega
  rcases hτ with h | ⟨j, h1, h2, h4⟩
  · exact paired (funext fun k => hconj k (h k))
  · have hij : i ≠ j := fun h => by subst h; exact hi (Alg.conj_su2 h1 _)
    obtain ⟨e1, e2, e3⟩ := Alg.couples_su2 h1 (hcτ.1 j)
    rw [h2] at e1 e2 e3
    by_cases hspin : (A j).spin (g.rep j) = (A j).spin (f.rep j)
    · refine paired (funext fun k => ?_)
      by_cases hk : k = j
      · subst hk
        show g.rep k = (A k).conj (f.rep k)
        rw [Alg.conj_su2 h1]
        exact Alg.spin_inj h1 hspin
      · exact hconj k (h4 k hk)
    -- otherwise the spins differ by one
    have hrest : g.rest j = f.rest j := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hconj k (h4 k (Finset.mem_erase.1 hk).1), Alg.dim_conj]
    have cf := f.comps_eq j
    have cg := g.comps_eq j
    rw [Alg.dim_su2 h1] at cf cg
    rw [hrest] at cg
    have hdvd : (A i).dim (f.rep i) ∣ f.rest j := Finset.dvd_prod_of_mem (fun k => (A k).dim (f.rep k)) (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
    have hd3 := Alg.three_le_of_complex hi
    have cf' := f.comps_eq i
    have cg' := g.comps_eq i
    have hdg : (A i).dim (g.rep i) = (A i).dim (f.rep i) := by rw [hgi, Alg.dim_conj]
    rw [hdg] at cg'
    have hcubf : f.cubicAt i = (A i).cubic (f.rep i) * f.rest i := rfl
    have hcubg : g.cubicAt i = -(A i).cubic (f.rep i) * g.rest i := by
      show (A i).cubic (g.rep i) * _ = _
      rw [hgi, Alg.cubic_conj]
    generalize (A j).spin (f.rep j) = t at *
    generalize (A j).spin (g.rep j) = t' at *
    generalize f.rest j = D at *
    generalize hd : (A i).dim (f.rep i) = d at *
    have hDpos : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · rw [h, mul_zero] at cf; omega
      · exact h
    have hdD := Nat.le_of_dvd hDpos hdvd
    have ht : t' = t + 2 ∨ t = t' + 2 := by
      obtain ⟨m, hm⟩ := e1
      omega
    have htot : f.comps + g.comps = (t + t' + 2) * D := by rw [cf, cg]; ring
    have h4D : 4 * D ≤ f.comps + g.comps := by rw [htot]; exact Nat.mul_le_mul_right D (by omega)
    by_cases h5 : 5 ≤ D
    · omega
    -- now D = d is 3 or 4
    have hDd : D = d := by
      obtain ⟨m, hm⟩ := hdvd
      have : m = 1 := by
        by_contra hne
        have : 2 ≤ m := by
          rcases m with _ | _ | m
          · omega
          · exact absurd rfl hne
          · omega
        have : d * 2 ≤ D := by rw [hm]; exact Nat.mul_le_mul_left d this
        omega
      rw [hm, this, mul_one]
    obtain ⟨hA, hsu3⟩ := Alg.small_complex hi (by rw [hd]; omega)
    have rf : f.rest i = t + 1 := by
      have : d * f.rest i = d * (t + 1) := by rw [← cf', cf, hDd]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have rg : g.rest i = t' + 1 := by
      have : d * g.rest i = d * (t' + 1) := by rw [← cg', cg, hDd]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hsum := hcub i
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, hcubf, hcubg, rf, rg] at hsum
    have hR : (R.map (GField.cubicAt i)).sum = 2 ∨ (R.map (GField.cubicAt i)).sum = -2 := by
      rcases hA with h | h <;> rcases ht with h' | h' <;> rw [h, h'] at hsum <;> push_cast at hsum <;> omega
    by_cases hD4 : D = 4
    · -- a further field with an anomaly
      have : ∃ h ∈ R, h.cubicAt i ≠ 0 := by
        by_contra hno
        push Not at hno
        have : (R.map (GField.cubicAt i)).sum = 0 := Multiset.sum_eq_zero fun x hx => by
          obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hx
          exact hno h hh
        omega
      obtain ⟨h, hh, h0⟩ := this
      have h3 := (Alg.three_le_of_complex (fun hr => h0 (cubicAt_real hr))).trans (dim_le_comps i h)
      have := gsz_le hh
      omega
    · have hD3 : D = 3 := by omega
      have hi3 := hsu3 (by rw [hd]; omega)
      by_cases ht4 : 4 ≤ t + t'
      · have : 6 * D ≤ f.comps + g.comps := by rw [htot]; exact Nat.mul_le_mul_right D (by omega)
        omega
      · by_contra hlt
        have h5 := cubic_five (M := R.map (shadow i)) (by rw [shadow_sz hi3]; omega)
        rw [shadow_cb hi3, shadow_sz hi3] at h5
        rcases hR with h | h <;> rw [h] at h5 <;> omega

end Paper2
