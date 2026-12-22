# 样条理论

本书从具体例子进入样条理论，逐步建立定义与基本结论。

当前版本为扩写中的阶段稿。

## 正文

1. [三点之间的自然三次样条](01_introduction_to_spline_theory.md)
2. [B 样条怎样在局部支撑上拼成常数](02_spline_local_bases.md)
3. [加一个样条节点为什么不必改变原曲线](03_knot_insertion_invariance.md)
4. [分段三次多项式怎样接成 C¹](04_cubic_hermite_piecewise_splines.md)
5. [自然三次样条为什么最小弯曲能量](05_variational_natural_cubic_splines.md)
6. [数据带噪时，样条不必穿过每个点](06_cubic_smoothing_spline_variational.md)
7. [平滑矩阵和不重算的留一预测](07_smoothing_matrix_and_leave_one_out.md)
8. [首尾接成环：周期三次样条](08_periodic_cubic_splines_and_seam_matching.md)
9. [均匀周期网格上的插值误差与频率平滑](09_uniform_periodic_error_and_fourier_smoothing.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

各章从所需先修与可检验的例子出发。

第六章由自然样条的最小弯曲性质构造三次平滑样条，第七章用矩阵谱解释平滑强度，并推导留一误差的精确公式。第八章用周期接缝改变最小弯曲的边界条件，第九章在均匀周期网格上给出插值误差和频率增益。后续可讨论非均匀惩罚和多维推广。
