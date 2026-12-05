import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R3_H3_R3_H2_R1.H1 :=
  fun _ _ _ h k => (pow_dvd_pow_of_dvd (Nat.dvd_factorial h.pos k) _).mul_left _
