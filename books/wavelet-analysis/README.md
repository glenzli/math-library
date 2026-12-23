# 小波分析

本书从具体例子进入小波分析，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [成对平均和差怎样构成 Haar 系数](01_introduction_to_wavelet_analysis.md)
2. [从局部平均到区间上的 Haar 基](02_dyadic_averages_and_continuous_haar_basis.md)
3. [整条实线上的 Haar 多分辨率](03_real_line_multiresolution_haar.md)
4. [两个短滤波器怎样做到完全重建](04_finite_orthogonal_filter_banks.md)
5. [有限小波怎样处理边界，怎样只留几项](05_periodic_finite_wavelets_and_sparse_approximation.md)
6. [小波阈值怎样把噪声和细节分开](06_orthogonal_wavelet_thresholding_and_risk.md)
7. [四个权怎样长成连续尺度函数](07_four_tap_cascade_and_scaling_function.md)
8. [由四抽头尺度函数得到连续小波基](08_continuous_four_tap_wavelet_basis.md)
9. [一个跳变正好落在格线上，小波还能看见吗](09_haar_jumps_and_shifted_grids.md)
10. [逐层细节能量，怎样量出半阶以下的光滑](10_haar_fractional_sobolev_norms.md)
11. [允许只留 N 项时，系数要衰减多快](11_best_n_term_approximation_and_weak_sequences.md)
12. [分片光滑能压缩多少，边缘何时成瓶颈](12_piecewise_smooth_signals_and_tensor_edges.md)
13. [先预测奇数点，再用差值校正粗尺度](13_wavelet_lifting_predict_update_and_moments.md)
14. [何时能把一个有限滤波器拆成一串提升步](14_polyphase_laurent_matrices_and_lifting_factorization.md)
15. [当平移和尺度都连续时，小波怎样把信号合回去](15_continuous_wavelets_and_calderon_reconstruction.md)
16. [给细尺度加权，能测全局光滑，也能看见一个尖点](16_continuous_wavelet_sobolev_energy_and_local_cusps.md)
17. [粗带与细带都可再分，怎样剪树才仍是一组基](17_wavelet_packet_trees_and_orthogonal_prunings.md)
18. [怎样在一棵小波包树里挑出最省的一组基](18_best_basis_dynamic_programs_and_hard_budgets.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第五章区分周期边界与真实接缝，给出正交变换的最佳少项逼近。第六章在有限高斯观测中分析软硬阈值和误差；第七、八章从四抽头权构造连续尺度函数、实线正交小波基和定量逼近。这是一个固定四抽头系统的证明，不代替一般滤波器收敛与正则性理论。第九章回到 Haar 系统识别跳变与网格位相，第十章用 Haar 层能量等价刻画半阶以下的分数 Sobolev 正则性。第十一章通过重排平方尾和刻画最佳少项逼近与弱序列界；第十二章用消失矩和边缘盒计数解释一维分片光滑与高维张量边缘的不同速率。
