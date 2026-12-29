# #h-4459d31dd30d334b 斜平面上的线性面积

命题 #h-e834c5ea3c5e6b04（斜平面上的线性面积）：若 $A$ 满列秩，则对每个 Borel 集 $E\subset\mathbb R^m$，
$$
\mathscr H^m(AE)=J_m A\,\mathcal L^m(E).
\tag{8.2}
$$
若 $A$ 秩小于 $m$，则 $\mathscr H^m(AE)=0$；此时不必把零乘以可能无穷的 $\mathcal L^m(E)$。

**证明。** 满秩时，给 $A(\mathbb R^m)$ 选一个正交坐标同构 $Q:\mathbb R^m\to A(\mathbb R^m)$，写 $A=QB$。$Q$ 保距、$B$ 是可逆的 $m\times m$ 矩阵，且 $A^{\mathsf T}A=B^{\mathsf T}B$，故 $J_m A=|\det B|$。命题 8.1 与 Lebesgue 测度的线性换元给出（8.2）。若秩为 $r<m$，像包含于一个 $r$ 维线性平面。在该平面的任一有界盒上，$O(N^r)$ 个直径 $O(N^{-1})$ 的小盖片已足够，因而原始 $m$ 次费用随 $N$ 增大趋于零。用可数个这样的有界盒耗尽平面，结论随可列次可加性成立。
