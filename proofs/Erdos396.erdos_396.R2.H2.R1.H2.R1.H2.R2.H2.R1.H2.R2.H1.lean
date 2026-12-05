import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 :=
  fun n p i h hp => ⟨1, le_refl 1, by rw [pow_one, h]; exact hp⟩
