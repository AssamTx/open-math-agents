import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1
import Mathlib

/-! In a proper edge coloring of an odd complete graph, every color is missing at a vertex. -/
namespace MissingColors

open Finset

theorem injective (p : ℕ) (hp : Odd p) (Q : Finset (Fin (2*p-3))) (hQ : Q.card = p)
    (e : Fin (2*p-3) → Fin (2*p-3) → Fin p)
    (hsym : ∀ a ∈ Q, ∀ b ∈ Q, e a b = e b a)
    (hlocal : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, b ≠ a → c ≠ a → b ≠ c → e a b ≠ e a c)
    (f : Fin (2*p-3) → Fin p)
    (hmiss : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → e a b ≠ f a) : Set.InjOn f Q := by
  classical
  have himage (a : Fin (2*p-3)) (ha : a ∈ Q) :
      (Q.erase a).image (e a) = (univ : Finset (Fin p)).erase (f a) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
      obtain ⟨hba, hbQ⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨hmiss a ha b hbQ hba.symm, mem_univ _⟩
    · have hi : Set.InjOn (e a) ((Q.erase a : Finset (Fin (2*p-3))) : Set _) := by
        intro b hb c hc hbc
        obtain ⟨hba, hbQ⟩ := mem_erase.mp (show b ∈ Q.erase a from hb)
        obtain ⟨hca, hcQ⟩ := mem_erase.mp (show c ∈ Q.erase a from hc)
        by_contra! hne
        exact hlocal a ha b hbQ c hcQ hba hca hne hbc
      rw [card_image_of_injOn hi, card_erase_of_mem ha, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, hQ]
  let F : Q → Fin p := fun a => f a
  have hs : Function.Surjective F := by
    intro c
    by_contra! hnone
    have hchoose (a : Q) : ∃ b : Q, b ≠ a ∧ e a b = c := by
      have hc : c ∈ (Q.erase (a : Fin (2*p-3))).image (e a) := by
        rw [himage a a.property]
        exact mem_erase.mpr ⟨(hnone a).symm, mem_univ _⟩
      obtain ⟨b, hb, he⟩ := mem_image.mp hc
      obtain ⟨hba, hbQ⟩ := mem_erase.mp hb
      exact ⟨⟨b, hbQ⟩, fun heq => hba (congrArg Subtype.val heq), he⟩
    choose τ hne hcolor using hchoose
    have hinv : Function.Involutive τ := by
      intro a
      apply Subtype.ext
      by_contra! hne'
      have ht₁ : (τ (τ a)).val ≠ (τ a).val := fun h => hne (τ a) (Subtype.ext h)
      have ht₂ : a.val ≠ (τ a).val := fun h => hne a (Subtype.ext h.symm)
      exact hlocal (τ a) (τ a).property (τ (τ a)) (τ (τ a)).property a a.property ht₁ ht₂ hne'
        ((hcolor (τ a)).trans ((hsym (τ a) (τ a).property a a.property).trans (hcolor a)).symm)
    obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
      (σ := Function.Involutive.toPerm τ hinv) (by rw [Fintype.card_coe, hQ]; exact hp.not_two_dvd_nat)
      (by ext a; simp [sq, hinv a])
    exact hne a ha
  have hcards : Fintype.card Q = Fintype.card (Fin p) := by rw [Fintype.card_coe, hQ, Fintype.card_fin]
  have hinj := ((Fintype.bijective_iff_surjective_and_card F).mpr ⟨hs, hcards⟩).1
  intro a ha b hb h
  exact congrArg Subtype.val (hinj (show F ⟨a, ha⟩ = F ⟨b, hb⟩ from h))

end MissingColors

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R1.H2 := MissingColors.injective