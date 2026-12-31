/-
Copies that agree only under the simple factors.

In the main theorems the copies are identical. Here they are only required to agree as representations of SU(3) and SU(2), and
their charges may differ from copy to copy.

* Without scalar fields the least number is smaller. For an odd number N of copies, three or more, it is 12 + 14 N, and a
  content with 54 kinds for three copies is given.
* For three copies whose quarks all obtain mass from scalar fields the least number is 61, as for identical copies. A copy
  with 14 components would need three doublets without color whose charges add to zero together with their cubes. For three
  numbers this means that two of them are opposite, and the two doublets would have a mass that the forces allow.
* For five copies the last step fails, and a content with a smaller number is given.
-/
import TheScalarField

set_option autoImplicit false

namespace Paper2

variable {ι κ : Type}

/-- The fields of all copies. The copies need not be equal. -/
def together {N : ℕ} (F : Fin N → κ → Field ι) : Fin N × κ → Field ι := fun x => F x.1 x.2

/-- The copies agree as representations of SU(3) and SU(2). -/
def Alike {N : ℕ} (F : Fin N → κ → Field ι) : Prop :=
  ∀ i j a, (F i a).p = (F j a).p ∧ (F i a).q = (F j a).q ∧ (F i a).t = (F j a).t

instance (f : Field ι) (p q t : ℕ) : Decidable (f.Is p q t) := inferInstanceAs (Decidable (f.p = p ∧ f.q = q ∧ f.t = t))

/-- A content without its charges. -/
def neutral (G : κ → Field ι) : κ → Field ι := fun a => ⟨(G a).p, (G a).q, (G a).t, fun _ => 0⟩

section
variable [Fintype κ]

theorem components_neutral (G : κ → Field ι) : components (neutral G) = components G := rfl

theorem handed_neutral {G : κ → Field ι} (h : Handed (content G)) : Handed (content (neutral G)) := by
  obtain ⟨p, q, t, h⟩ := h
  have e : ∀ p q t, number (content (neutral G)) p q t = number (content G) p q t := fun p q t => by
    simp only [number, content, Multiset.countP_map]
    rfl
  exact ⟨p, q, t, by rw [e, e]; exact h⟩

/-- Without the charges the content of one copy has no anomaly. -/
theorem balanced_neutral {N : ℕ} (hodd : Odd N) {F : Fin N → κ → Field ι} (hA : AnomalyFree (together F)) (hal : Alike F)
    (o : Fin N) : Balanced (content (neutral (F o))) := by
  refine balanced_of_copies hodd (neutral_anomalies (fun _ _ => rfl) ?_ ?_)
  · rw [← hA.color]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨h1, h2, h3⟩ := hal o x.1 x.2
    simp only [copies, neutral, together, Field.cubic, h1, h2, h3]
  · have e : ∑ x, (copies N (neutral (F o)) x).doublets = ∑ x, (together F x).doublets := by
      refine Finset.sum_congr rfl fun x _ => ?_
      obtain ⟨h1, h2, h3⟩ := hal o x.1 x.2
      simp only [copies, neutral, together, Field.doublets, h1, h2, h3]
    rw [e]
    exact hA.witten
end

/-! ## A copy with 14 components -/

/-- A content with 14 components, without anomaly and distinguished from its conjugate by SU(3) and SU(2), consists of
(3,2), two antitriplets and a doublet, or of the conjugate representations. -/
theorem fourteen_content {M : Multiset (Field ι)} (hb : Balanced M) (hh : Handed M) (h14 : sz M = 14) :
    ∃ f u d l, M = f ::ₘ u ::ₘ d ::ₘ l ::ₘ 0 ∧ l.Is 0 0 1 ∧
      ((f.Is 1 0 1 ∧ u.Is 0 1 0 ∧ d.Is 0 1 0) ∨ (f.Is 0 1 1 ∧ u.Is 1 0 0 ∧ d.Is 1 0 0)) := by
  obtain ⟨P, hP, hr, hbP, hhP⟩ := what_masses_leave _ M rfl hb
  have h1 := a_single_copy hbP (hhP hh)
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hP
  have hR : R = 0 := by
    apply eq_zero_of_sz
    have : sz (P + R) = sz P + sz R := by simp [sz]
    omega
  subst hR
  rw [add_zero] at *
  have no : ∀ f ∈ P, f.p ≠ f.q → ∀ g ∈ P, ¬ IsConj f g := by
    intro f hf hpq g hg hc
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
    rcases Multiset.mem_cons.1 hg with rfl | h
    · exact hpq hc.1
    · obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem h
      exact hr.pair _ _ _ rfl hc
  have main : ∀ {Q : Multiset (Field ι)} {f : Field ι}, Balanced Q → f ∈ Q → f.Is 1 0 1 →
      (∀ g ∈ Q, ¬ IsConj f g) → sz Q = 14 →
      ∃ u d l, Q = f ::ₘ u ::ₘ d ::ₘ l ::ₘ 0 ∧ u.Is 0 1 0 ∧ d.Is 0 1 0 ∧ l.Is 0 0 1 := by
    intro Q f hbQ hf hq hp hs
    obtain ⟨u, d, l, S, rfl, hu, hd, hl, -⟩ := with_a_lepton_doublet hbQ hf hq hp (by omega)
    have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
    rw [sz_cons, sz_cons, sz_cons, sz_cons] at hs
    have : S = 0 := eq_zero_of_sz (by omega)
    subst this
    exact ⟨u, d, l, rfl, hu, hd, hl⟩
  rcases feels_both_or_twenty_seven _ P rfl hb.cubic hh with ⟨f, hf, a, b⟩ | h27
  · rcases the_field_that_feels_both hb.cubic (by omega) hf a b with hq | hq
    · obtain ⟨u, d, l, h, hu, hd, hl⟩ := main hb hf hq (no f hf (by rw [hq.1, hq.2.1]; decide)) h14
      exact ⟨f, u, d, l, h, hl, Or.inl ⟨hq, hu, hd⟩⟩
    · obtain ⟨u, d, l, h, hu, hd, hl⟩ := main (Q := P.map Field.conj) (f := f.conj) hb.conj (Multiset.mem_map_of_mem _ hf) (Is_conj hq)
        (fun g hg hc => by
          obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
          refine no f hf (by rw [hq.1, hq.2.1]; decide) g' hg' ⟨hc.2.1, hc.1, hc.2.2.1, fun i => ?_⟩
          have := hc.2.2.2 i
          simp only [conj_y] at this
          linarith) (by rw [sz_conj]; exact h14)
      have back : ∀ g : Field ι, g.conj.conj = g := fun g => by simp [Field.conj]
      have h' := congrArg (Multiset.map Field.conj) h
      simp only [Multiset.map_map, Function.comp_def, back, Multiset.map_id', Multiset.map_cons, Multiset.map_zero] at h'
      exact ⟨f, u.conj, d.conj, l.conj, h', Is_conj hl, Or.inr ⟨hq, Is_conj hu, Is_conj hd⟩⟩
  · omega

/-! ## Three charges -/

/-- **Three is special.** Three charges that add to zero together with the products of any three of their values contain
two opposite ones. For one factor U(1): if x + y + z = 0 and x^3 + y^3 + z^3 = 0, then 3 x y z = 0. -/
theorem two_are_opposite {l : Fin 3 → ι → ℝ} (h1 : ∀ i, ∑ c, l c i = 0) (h3 : ∀ i j k, ∑ c, l c i * l c j * l c k = 0) :
    ∃ a b, a ≠ b ∧ ∀ i, l b i = -l a i := by
  have hz : ∀ i, l 2 i = -(l 0 i + l 1 i) := fun i => by
    have := h1 i
    rw [Fin.sum_univ_three] at this
    linarith
  have hT : ∀ i j, l 0 i ^ 2 * l 1 j + 2 * l 0 i * l 1 i * l 0 j + 2 * l 0 i * l 1 i * l 1 j + l 1 i ^ 2 * l 0 j = 0 := fun i j => by
    have := h3 i i j
    rw [Fin.sum_univ_three, hz i, hz j] at this
    linear_combination -this
  by_cases h0 : ∃ i, l 0 i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    have hii : l 1 i = 0 ∨ l 0 i + l 1 i = 0 := by
      have := hT i i
      have h : l 0 i * (l 1 i * (l 0 i + l 1 i)) = 0 := by linear_combination this / 3
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hi))
    rcases hii with h | h
    · refine ⟨0, 2, by decide, fun j => ?_⟩
      have := hT i j
      rw [h] at this
      have h' : l 0 i ^ 2 * l 1 j = 0 := by linear_combination this
      rw [hz j, (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hi), add_zero]
    · refine ⟨0, 1, by decide, fun j => ?_⟩
      have := hT i j
      rw [show l 1 i = -l 0 i by linarith] at this
      have h' : l 0 i ^ 2 * (l 0 j + l 1 j) = 0 := by linear_combination -this
      have := (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hi)
      linarith
  · push Not at h0
    exact ⟨1, 2, by decide, fun j => by rw [hz j, h0 j, zero_add]⟩

/-! ## All quarks obtain mass from one doublet -/

/-- One scalar doublet of the charge `h` gives mass to all quarks of the types (p,q;2) and (q,p;1). The rows of the mass matrix `m`
are the upper and lower components of the doublets, its columns the fields without weak isospin. It is square and not singular, and
an entry can be different from zero only if the coupling to the doublet or to its conjugate is neutral. -/
def Matched {X : Type} [Fintype X] (F : X → Field ι) (h : ι → ℝ) (p q : ℕ) : Prop :=
  ∃ (_ : Fintype {x // (F x).Is p q 1}) (_ : DecidableEq {x // (F x).Is p q 1})
    (e : {x // (F x).Is p q 1} × Bool ≃ {x // (F x).Is q p 0})
    (m : Matrix ({x // (F x).Is p q 1} × Bool) ({x // (F x).Is p q 1} × Bool) ℂ), m.det ≠ 0 ∧
      ∀ r s, m r s ≠ 0 → ∀ i, (F r.1).y i + (F (e s)).y i + (if r.2 then h i else -h i) = 0

/-- Scalar fields give mass to all quarks while SU(3) is unbroken: there is a doublet without color, and if there is only one, it
gives mass to all. -/
def AllQuarksMassive {X : Type} [Fintype X] (F : X → Field ι) (S : Multiset (Field ι)) : Prop :=
  (∃ σ ∈ S, σ.Is 0 0 1) ∧ ∀ σ R, S = σ ::ₘ R → σ.Is 0 0 1 → (∀ τ ∈ R, ¬ τ.Is 0 0 1) → Matched F σ.y 1 0 ∧ Matched F σ.y 0 1

/-- A matrix that is not singular has an entry different from zero in every column, in different rows. -/
theorem entries_of_det {R : Type} [Fintype R] [DecidableEq R] {m : Matrix R R ℂ} (h : m.det ≠ 0) :
    ∃ π : Equiv.Perm R, ∀ r, m (π r) r ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨r, hr⟩ := hc π
  have : ∏ i, m (π i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ r) hr
  exact (congrArg (fun z => Equiv.Perm.sign π • z) this).trans (smul_zero _)

/-- The sum over a part of a finite set. -/
theorem sum_part {X : Type} [Fintype X] (A : X → Prop) [DecidablePred A] [Fintype {x // A x}] (g : X → ℝ) :
    ∑ x : {x // A x}, g x = ∑ x, if A x then g x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

/-- **The charges of the leptons.** Let the quarks (p,q;2) and (q,p;1) obtain mass from one doublet, and let the remaining fields be
`l`. If the anomalies cancel, the charges of the remaining doublets add to zero, together with all products of three. -/
theorem lepton_sums {X : Type} [Fintype X] {F : X → Field ι} {h : ι → ℝ} {p q : ℕ} (hm : Matched F h p q)
    {l : Fin 3 → ι → ℝ}
    (glu : ∀ i, ∑ x, (if (F x).Is p q 1 then 2 * (F x).y i else 0) + ∑ x, (if (F x).Is q p 0 then (F x).y i else 0) = 0)
    (weak : ∀ i, ∑ x, (if (F x).Is p q 1 then 3 * (F x).y i else 0) + ∑ c, l c i = 0)
    (grav : ∀ i, ∑ x, (if (F x).Is p q 1 then 6 * (F x).y i else 0) + ∑ x, (if (F x).Is q p 0 then 3 * (F x).y i else 0) + ∑ c, 2 * l c i = 0)
    (cub : ∀ i j k, ∑ x, (if (F x).Is p q 1 then 6 * ((F x).y i * (F x).y j * (F x).y k) else 0)
      + ∑ x, (if (F x).Is q p 0 then 3 * ((F x).y i * (F x).y j * (F x).y k) else 0) + ∑ c, 2 * (l c i * l c j * l c k) = 0) :
    (∀ i, ∑ c, l c i = 0) ∧ ∀ i j k, ∑ c, l c i * l c j * l c k = 0 := by
  classical
  obtain ⟨_, _, e, m, hdet, hent⟩ := hm
  obtain ⟨π, hπ⟩ := entries_of_det hdet
  have hy : ∀ s i, (F (e s)).y i = -(F (π s).1).y i - (if (π s).2 then h i else -h i) := fun s i => by
    have := hent _ _ (hπ s) i
    linarith
  have : Fintype {x // (F x).Is q p 0} := Fintype.ofEquiv _ e
  have cols : ∀ g : (ι → ℝ) → ℝ, ∑ x : {x // (F x).Is q p 0}, g (F x).y =
      ∑ x : {x // (F x).Is p q 1}, (g (fun i => -(F x).y i - h i) + g (fun i => -(F x).y i + h i)) := by
    intro g
    rw [← e.sum_comp]
    have : ∀ s, g (F (e s)).y = (fun r : {x // (F x).Is p q 1} × Bool => g (fun i => -(F r.1).y i - (if r.2 then h i else -h i))) (π s) := by
      intro s
      show _ = g _
      exact congrArg g (funext (hy s))
    rw [Finset.sum_congr rfl fun s _ => this s]
    refine (Equiv.sum_comp π (fun r : {x // (F x).Is p q 1} × Bool => g (fun i => -(F r.1).y i - (if r.2 then h i else -h i)))).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hl : ∀ i, ∑ c, l c i = 0 := fun i => by
    have h1 := glu i
    have h2 := grav i
    rw [← sum_part, ← sum_part] at h1 h2
    simp only [← Finset.mul_sum] at h1 h2
    linarith
  refine ⟨hl, fun i j k => ?_⟩
  have hQ : ∀ i, ∑ x : {x // (F x).Is p q 1}, (F x).y i = 0 := fun i => by
    have h1 := weak i
    rw [← sum_part, hl i] at h1
    simp only [← Finset.mul_sum] at h1
    linarith
  have h3 := cub i j k
  rw [← sum_part, ← sum_part] at h3
  simp only [← Finset.mul_sum] at h3
  rw [cols (fun y => y i * y j * y k)] at h3
  have expand : ∑ x : {x // (F x).Is p q 1}, ((-(F x).y i - h i) * (-(F x).y j - h j) * (-(F x).y k - h k)
      + (-(F x).y i + h i) * (-(F x).y j + h j) * (-(F x).y k + h k)) =
      -2 * ∑ x : {x // (F x).Is p q 1}, (F x).y i * (F x).y j * (F x).y k - 2 * (h j * h k) * ∑ x : {x // (F x).Is p q 1}, (F x).y i
        - 2 * (h i * h k) * ∑ x : {x // (F x).Is p q 1}, (F x).y j - 2 * (h i * h j) * ∑ x : {x // (F x).Is p q 1}, (F x).y k := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [expand, hQ, hQ, hQ] at h3
  linarith

/-! ## The two numbers -/

section
variable [Fintype κ] [Fintype ι]

/-- **Fifty-four.** An odd number N of copies, three or more, that agree under SU(3) and SU(2) and whose charges may differ has at
least 12 + 14 N kinds of states, if the anomalies cancel, no mass is allowed, and the simple factors distinguish a copy from its
conjugate. -/
theorem least_kinds_of_alike_copies {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : Fin N → κ → Field ι} (hal : Alike F)
    (hA : AnomalyFree (together F)) (hm : NoMass (together F)) (o : Fin N) (hh : Handed (content (F o))) :
    14 ≤ components (F o) ∧ 12 + 14 * N ≤ 11 + Fintype.card ι + N * components (F o) := by
  have hb := balanced_neutral hodd hA hal o
  have h14 : 14 ≤ components (F o) := by
    rw [← components_neutral, components_eq]
    exact a_single_copy hb (handed_neutral hh)
  refine ⟨h14, ?_⟩
  have hN : N * 14 ≤ N * components (F o) := Nat.mul_le_mul_left N h14
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have hcop : together F = copies N (F o) := by
      funext x
      obtain ⟨h1, h2, h4⟩ := hal x.1 o x.2
      simp only [together, copies]
      cases hx : F x.1 x.2
      cases hy : F o x.2
      rw [hx, hy] at h1 h2 h4
      simp only [Field.mk.injEq]
      exact ⟨h1, h2, h4, funext fun i => isEmptyElim i⟩
    rw [hcop] at hA hm
    have hb' := balanced_of_copies hodd hA
    rcases feels_both_or_twenty_seven _ (content (F o)) rfl hb'.cubic hh with ⟨f, hf, a, b⟩ | h27
    · obtain ⟨x, rfl⟩ := mem_content.1 hf
      have h18 := without_charges hodd h3 ⟨⟨x, a, b⟩, hA, hm⟩
      have : N * 18 ≤ N * components (F o) := Nat.mul_le_mul_left N h18
      omega
    · rw [← components_eq] at h27
      have : N * 27 ≤ N * components (F o) := Nat.mul_le_mul_left N h27
      omega
  · omega

omit [Fintype ι] in
/-- **Fourteen is not enough for massive quarks.** Three copies with 14 components cannot have massive quarks from one scalar
doublet: two of the doublets without color would have an allowed mass. -/
theorem not_fourteen {F : Fin 3 → κ → Field ι} (hal : Alike F) (hA : AnomalyFree (together F)) (hm : NoMass (together F))
    (hh : Handed (content (F 0))) {h : ι → ℝ} (h1 : Matched (together F) h 1 0) (h2 : Matched (together F) h 0 1) :
    components (F 0) ≠ 14 := by
  classical
  intro h14
  have hb := balanced_neutral (by decide) hA hal 0
  obtain ⟨f, u, d, l, hM, hl, htype⟩ := fourteen_content hb (handed_neutral hh) (by rw [← components_eq]; exact h14)
  have same : ∀ (x : Fin 3 × κ) p q t, (together F x).Is p q t ↔ (neutral (F 0) x.2).Is p q t := fun x p q t => by
    obtain ⟨a, b, c⟩ := hal x.1 0 x.2
    simp only [together, Field.Is, neutral, a, b, c]
  have cov : ∀ a, neutral (F 0) a = f ∨ neutral (F 0) a = u ∨ neutral (F 0) a = d ∨ neutral (F 0) a = l := fun a => by
    have : neutral (F 0) a ∈ content (neutral (F 0)) := mem_content.2 ⟨a, rfl⟩
    rw [hM] at this
    simpa using this
  have one : ∃ b, ∀ a, (neutral (F 0) a).Is 0 0 1 ↔ a = b := by
    have hc : Multiset.countP (fun g : Field ι => g.Is 0 0 1) (content (neutral (F 0))) = 1 := by
      rw [hM]
      have hf : ¬ f.Is 0 0 1 := by rcases htype with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> rintro ⟨a, b, -⟩ <;> [skip; skip] <;> [exact absurd (h.1.symm.trans a) (by decide); exact absurd (h.2.1.symm.trans b) (by decide)]
      have hu : ¬ u.Is 0 0 1 := by
        rintro ⟨-, -, c⟩
        rcases htype with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact absurd (h.2.2.symm.trans c) (by decide)
      have hd : ¬ d.Is 0 0 1 := by
        rintro ⟨-, -, c⟩
        rcases htype with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> exact absurd (h.2.2.symm.trans c) (by decide)
      simp only [Multiset.countP_cons, if_neg hf, if_neg hu, if_neg hd, if_pos hl, Multiset.countP_zero]
    rw [content, Multiset.countP_map] at hc
    have hc' : (Finset.univ.filter fun a => (neutral (F 0) a).Is 0 0 1).card = 1 := hc
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc'
    refine ⟨b, fun a => ?_⟩
    have := Finset.ext_iff.1 hb a
    simpa using this
  obtain ⟨b, hbl⟩ := one
  -- the sums over all fields, split into the three types
  have main : ∀ p q : ℕ, (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) →
      (∀ a, (neutral (F 0) a).Is p q 1 ∨ (neutral (F 0) a).Is q p 0 ∨ (neutral (F 0) a).Is 0 0 1) → Matched (together F) h p q → False := by
    intro p q hpq htypes hmat
    have split : ∀ (w : Field ι → ℝ) (c1 c2 c3 : ℝ) (g : (ι → ℝ) → ℝ),
        (∀ f : Field ι, f.Is p q 1 → w f = c1) → (∀ f : Field ι, f.Is q p 0 → w f = c2) → (∀ f : Field ι, f.Is 0 0 1 → w f = c3) →
        ∑ x, w (together F x) * g (together F x).y = ∑ x, (if (together F x).Is p q 1 then c1 * g (together F x).y else 0)
          + ∑ x, (if (together F x).Is q p 0 then c2 * g (together F x).y else 0) + ∑ c, c3 * g (F c b).y := by
      intro w c1 c2 c3 g h1 h2 h3
      have hlast : ∑ c, c3 * g (F c b).y = ∑ x, (if (together F x).Is 0 0 1 then c3 * g (together F x).y else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        have : ∀ a, (if (together F (c, a)).Is 0 0 1 then c3 * g (together F (c, a)).y else 0) = if a = b then c3 * g (F c a).y else 0 := fun a => by
          by_cases hab : a = b
          · rw [if_pos ((same (c, a) 0 0 1).2 ((hbl a).2 hab)), if_pos hab]
            rfl
          · rw [if_neg fun h => hab ((hbl a).1 ((same (c, a) 0 0 1).1 h)), if_neg hab]
        rw [Finset.sum_congr rfl fun a _ => this a]
        simp
      rw [hlast, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases htypes x.2 with h | h | h
      · have h' := (same x p q 1).2 h
        have n2 : ¬ (together F x).Is q p 0 := fun h'' => absurd (h'.2.2.symm.trans h''.2.2) (by decide)
        have n3 : ¬ (together F x).Is 0 0 1 := fun h'' => by
          have e1 := h'.1.symm.trans h''.1
          have e2 := h'.2.1.symm.trans h''.2.1
          omega
        rw [if_pos h', if_neg n2, if_neg n3, h1 _ h', add_zero, add_zero]
      · have h' := (same x q p 0).2 h
        have n1 : ¬ (together F x).Is p q 1 := fun h'' => absurd (h'.2.2.symm.trans h''.2.2) (by decide)
        have n3 : ¬ (together F x).Is 0 0 1 := fun h'' => absurd (h'.2.2.symm.trans h''.2.2) (by decide)
        rw [if_neg n1, if_pos h', if_neg n3, h2 _ h', add_zero, zero_add]
      · have h' := (same x 0 0 1).2 h
        have n1 : ¬ (together F x).Is p q 1 := fun h'' => by
          have e1 := h'.1.symm.trans h''.1
          have e2 := h'.2.1.symm.trans h''.2.1
          omega
        have n2 : ¬ (together F x).Is q p 0 := fun h'' => absurd (h'.2.2.symm.trans h''.2.2) (by decide)
        rw [if_neg n1, if_neg n2, if_pos h', h3 _ h', zero_add, zero_add]
    have dims : ∀ {P Q T : ℕ} (f : Field ι), f.Is P Q T → f.size = colorDim P Q * (T + 1) ∧ f.doublets = colorDim P Q * weakIndex T ∧ f.gluon = colorIndex P Q * (T + 1) :=
      fun f h => ⟨(size_eq f h).1, (size_eq f h).2.2.1, (size_eq f h).2.2.2⟩
    have v : colorDim p q = 3 ∧ colorDim q p = 3 ∧ colorIndex p q = 1 ∧ colorIndex q p = 1 ∧ colorDim 0 0 = 1 ∧ colorIndex 0 0 = 0 ∧ weakIndex 1 = 1 ∧ weakIndex 0 = 0 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
    obtain ⟨s1, s3⟩ := lepton_sums hmat (l := fun c => (F c b).y)
      (fun i => by
        have := hA.gluons i
        rw [split (fun f => (f.gluon : ℝ)) 2 1 0 (fun y => y i) (fun f h => by rw [(dims f h).2.2, v3]; norm_num)
          (fun f h => by rw [(dims f h).2.2, v4]; norm_num) (fun f h => by rw [(dims f h).2.2, v6]; norm_num)] at this
        simpa using this)
      (fun i => by
        have := hA.weak i
        rw [split (fun f => (f.doublets : ℝ)) 3 0 1 (fun y => y i) (fun f h => by rw [(dims f h).2.1, v1, v7]; norm_num)
          (fun f h => by rw [(dims f h).2.1, v8]; norm_num) (fun f h => by rw [(dims f h).2.1, v5, v7]; norm_num)] at this
        simpa using this)
      (fun i => by
        have := hA.gravity i
        rw [split (fun f => (f.size : ℝ)) 6 3 2 (fun y => y i) (fun f h => by rw [(dims f h).1, v1]; norm_num)
          (fun f h => by rw [(dims f h).1, v2]; norm_num) (fun f h => by rw [(dims f h).1, v5]; norm_num)] at this
        exact this)
      (fun i j k => by
        have := hA.charges i j k
        rw [split (fun f => (f.size : ℝ)) 6 3 2 (fun y => y i * y j * y k) (fun f h => by rw [(dims f h).1, v1]; norm_num)
          (fun f h => by rw [(dims f h).1, v2]; norm_num) (fun f h => by rw [(dims f h).1, v5]; norm_num)] at this
        exact this)
    obtain ⟨x, y, hxy, hop⟩ := two_are_opposite s1 s3
    have tx : ∀ c, (together F (c, b)).Is 0 0 1 := fun c => (same (c, b) 0 0 1).2 ((hbl b).2 rfl)
    exact hm.pair (x, b) (y, b) (fun h => hxy (Prod.mk.inj h).1)
      ⟨(tx y).1.trans (tx x).2.1.symm, (tx y).2.1.trans (tx x).1.symm, (tx y).2.2.trans (tx x).2.2.symm, hop⟩
  rcases htype with ⟨hf, hu, hd⟩ | ⟨hf, hu, hd⟩
  · refine main 1 0 (Or.inl ⟨rfl, rfl⟩) (fun a => ?_) h1
    rcases cov a with h | h | h | h <;> rw [h]
    exacts [Or.inl hf, Or.inr (Or.inl hu), Or.inr (Or.inl hd), Or.inr (Or.inr hl)]
  · refine main 0 1 (Or.inr ⟨rfl, rfl⟩) (fun a => ?_) h2
    rcases cov a with h | h | h | h <;> rw [h]
    exacts [Or.inl hf, Or.inr (Or.inl hu), Or.inr (Or.inl hd), Or.inr (Or.inr hl)]

omit [Fintype κ] [Fintype ι] in
/-- A doublet without color has four real components. -/
theorem four_of_doublet {σ : Field ι} (h : σ.Is 0 0 1) : realComponents σ = 4 := by
  have h1 : σ.size = 2 := (size_eq σ h).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
  rw [realComponents, if_neg fun hc => absurd hc.2 (by rw [h.2.2]; decide), h1]

/-- **Sixty-one without equal charges.** Three copies need only agree as representations of SU(3) and SU(2), and their charges may
differ. If the anomalies cancel, no mass is allowed, the simple factors distinguish a copy from its conjugate, and scalar fields give
mass to all quarks, there are at least 61 kinds of states. With 61 there is one factor U(1), a copy has 15 components, and the scalar
field is one doublet. -/
theorem sixty_one_without_equal_charges {F : Fin 3 → κ → Field ι} (hal : Alike F) (hA : AnomalyFree (together F))
    (hm : NoMass (together F)) (hh : Handed (content (F 0))) {S : Multiset (Field ι)} (hS : AllQuarksMassive (together F) S) :
    61 ≤ 11 + Fintype.card ι + 3 * components (F 0) + scalars S ∧
      (11 + Fintype.card ι + 3 * components (F 0) + scalars S = 61 →
        Fintype.card ι = 1 ∧ components (F 0) = 15 ∧ ∃ σ : Field ι, S = {σ} ∧ σ.Is 0 0 1) := by
  obtain ⟨h14, h54⟩ := least_kinds_of_alike_copies (by decide) le_rfl hal hA hm 0 hh
  obtain ⟨⟨σ, hσ, hσ1⟩, hS2⟩ := hS
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hσ
  have hsum : scalars (σ ::ₘ R) = 4 + scalars R := by
    rw [scalars, Multiset.map_cons, Multiset.sum_cons, four_of_doublet hσ1]
    rfl
  have two : components (F 0) = 14 → 4 ≤ scalars R := fun h => by
    by_contra hc
    refine absurd h ?_
    obtain ⟨m1, m2⟩ := hS2 σ R rfl hσ1 fun τ hτ ht => hc (by
      rw [← four_of_doublet ht]
      exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hτ))
    exact not_fourteen hal hA hm hh m1 m2
  have hι : components (F 0) < 18 → 1 ≤ Fintype.card ι := fun h => by
    by_contra h0
    have := (least_kinds_of_alike_copies (by decide) le_rfl hal hA hm 0 hh).2
    have h0' : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0'
    have hcop : together F = copies 3 (F 0) := by
      funext x
      obtain ⟨h1, h2, h4⟩ := hal x.1 0 x.2
      simp only [together, copies]
      cases hx : F x.1 x.2
      cases hy : F 0 x.2
      rw [hx, hy] at h1 h2 h4
      simp only [Field.mk.injEq]
      exact ⟨h1, h2, h4, funext fun i => isEmptyElim i⟩
    rw [hcop] at hA hm
    have hb' := balanced_of_copies (by decide) hA
    rcases feels_both_or_twenty_seven _ (content (F 0)) rfl hb'.cubic hh with ⟨f, hf, a, b⟩ | h27
    · obtain ⟨x, rfl⟩ := mem_content.1 hf
      have := without_charges (by decide) le_rfl ⟨⟨x, a, b⟩, hA, hm⟩
      omega
    · rw [← components_eq] at h27
      omega
  rw [hsum]
  by_cases h : components (F 0) = 14
  · have := two h
    have := hι (by omega)
    exact ⟨by omega, fun he => by omega⟩
  · by_cases h18 : components (F 0) < 18
    · have := hι h18
      refine ⟨by omega, fun he => ⟨by omega, by omega, σ, ?_, hσ1⟩⟩
      have hR : scalars R = 0 := by omega
      have : R = 0 := by
        by_contra hne
        obtain ⟨τ, hτ⟩ := Multiset.exists_mem_of_ne_zero hne
        have h1 := realComponents_pos τ
        have h2 : realComponents τ ≤ scalars R := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hτ)
        omega
      rw [this]
      rfl
    · exact ⟨by omega, fun he => by omega⟩
/-- **The budget.** If records as in Paper 1 show which of at least so many kinds of states are present, the budget is at least 61 ε. -/
theorem sixty_one_records {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 < ε) (md : Paper1.Floor price C ε)
    (none : price ∅ = 0) (B : Finset R) (a1 : price B ≤ C) {K : ℕ} (stands : (Fin K → Bool) → B → Bool) (apart : Function.Injective stands)
    {F : Fin 3 → κ → Field ι} (hal : Alike F) (hA : AnomalyFree (together F)) (hm : NoMass (together F)) (hh : Handed (content (F 0)))
    {S : Multiset (Field ι)} (hS : AllQuarksMassive (together F) S) (hK : 11 + Fintype.card ι + 3 * components (F 0) + scalars S ≤ K) :
    ε * 61 ≤ C := by
  have h1 := (sixty_one_without_equal_charges hal hA hm hh hS).1.trans hK
  have h2 := (a_record_for_each_kind pos md none B a1 stands apart).2.1
  have h3 : ε * 61 ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) pos.le
  linarith

end

/-! ## The examples -/

/-- Three copies with 14 components and charges that differ. The rows are the copies; the fields are (3,2), two antitriplets and a
doublet. -/
def fiftyFour (c : Fin 3) : Fin 4 → Field (Fin 1) :=
  ![⟨1, 0, 1, fun _ => 0⟩, ⟨0, 1, 0, fun _ => -1⟩, ⟨0, 1, 0, fun _ => ![2, 2, -1] c⟩, ⟨0, 0, 1, fun _ => ![1, 2, -3] c⟩]

/-- Five copies with 14 components. One scalar doublet of the charge 1 gives mass to all quarks. -/
def fiveCopies (c : Fin 5) : Fin 4 → Field (Fin 1) :=
  ![⟨1, 0, 1, fun _ => 0⟩, ⟨0, 1, 0, fun _ => -1⟩, ⟨0, 1, 0, fun _ => 1⟩, ⟨0, 0, 1, fun _ => ![1, 5, -7, -8, 9] c⟩]

theorem alike_fiftyFour : Alike fiftyFour := by
  intro i j a
  fin_cases a <;> exact ⟨rfl, rfl, rfl⟩

theorem alike_fiveCopies : Alike fiveCopies := by
  intro i j a
  fin_cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- **The number 54 is attained.** -/
theorem fifty_four_is_attained : AnomalyFree (together fiftyFour) ∧ NoMass (together fiftyFour) ∧
    Handed (content (fiftyFour 0)) ∧ 11 + Fintype.card (Fin 1) + 3 * components (fiftyFour 0) = 54 := by
  refine ⟨⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩, ⟨?_, ?_⟩, ⟨1, 0, 1, ?_⟩, ?_⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
    decide
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
    decide
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, together, fiftyFour, Field.gluon, colorIndex, colorDim]
    try norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, together, fiftyFour, Field.doublets, weakIndex, colorDim]
    try norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, together, fiftyFour, Field.size, colorDim]
    try norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, together, fiftyFour, Field.size, colorDim]
    try norm_num
  · rintro ⟨a, x⟩ ⟨b, y⟩ hab ⟨h1, h2, h3, h4⟩
    have := h4 0
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp [together, fiftyFour] at h1 h2 h3 this hab <;> norm_num at this
  · rintro ⟨a, x⟩ ⟨h1, h2, h3, h4⟩ he
    have := h4 0
    fin_cases a <;> fin_cases x <;> simp [together, fiftyFour] at h1 h2 h3 this he
  · decide
  · decide

/-- **For five copies equal charges are needed.** The content has no anomaly and no allowed mass, and with a scalar doublet of the
charge 1 there are 11 + 1 + 70 + 4 = 86 kinds, fewer than the 16 + 15 * 5 = 91 of identical copies. The doublet couples (3,2) of each copy
to both antitriplets. -/
theorem five_copies_with_fewer_kinds : AnomalyFree (together fiveCopies) ∧ NoMass (together fiveCopies) ∧
    Handed (content (fiveCopies 0)) ∧ 11 + Fintype.card (Fin 1) + 5 * components (fiveCopies 0) + 4 = 86 ∧
    ∀ c, (fiveCopies c 0).y 0 + (fiveCopies c 1).y 0 + 1 = 0 ∧ (fiveCopies c 0).y 0 + (fiveCopies c 2).y 0 - 1 = 0 := by
  refine ⟨⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩, ⟨?_, ?_⟩, ⟨1, 0, 1, ?_⟩, ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four]
    decide
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four]
    decide
  · simp [Fintype.sum_prod_type, Fin.sum_univ_four, together, fiveCopies, Field.gluon, colorIndex, colorDim]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four, together, fiveCopies, Field.doublets, weakIndex, colorDim]
    try norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four, together, fiveCopies, Field.size, colorDim]
    try norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four, together, fiveCopies, Field.size, colorDim]
    try norm_num
  · rintro ⟨a, x⟩ ⟨b, y⟩ hab ⟨h1, h2, h3, h4⟩
    have := h4 0
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp [together, fiveCopies] at h1 h2 h3 this hab <;> norm_num at this
  · rintro ⟨a, x⟩ ⟨h1, h2, h3, h4⟩ he
    have := h4 0
    fin_cases a <;> fin_cases x <;> simp [together, fiveCopies] at h1 h2 h3 this he
  · decide
  · decide
  · intro c
    fin_cases c <;> simp [fiveCopies]

end Paper2
