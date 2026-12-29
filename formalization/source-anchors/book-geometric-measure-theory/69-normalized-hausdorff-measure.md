# #h-a100dfc22d65bdba 归一化的 Hausdorff 测度

在第一章，$\mathcal H^s$ 以 $\sum_j(\operatorname{diam}U_j)^s$ 计费，没有在前面乘常数。取正整数 $m$，用单位立方体校准这个常数。这里先补上把 Borel 集用于可列可加的依据。设 $\mu=\mathcal H^m$，对距离严格为正的两个集合 $E,F$，当覆盖尺度小于两者距离时，没有任何盖片能同时接触两者。将盖片分开并让尺度趋于零，得到 $\mu(E\cup F)=\mu(E)+\mu(F)$。

命题 #h-72a9eb7ab78bd163（归一化的 Hausdorff 测度）：设
$$
c_m=\mathcal H^m([0,1]^m)\quad\text{（在 $\mathbb R^m$ 内计算）},
\qquad
\mathscr H^m=c_m^{-1}\mathcal H^m.
\tag{8.1}
$$
则 $0<c_m<\infty$。$\mathscr H^m$ 在 $\mathbb R^m$ 的 Borel 集上等于 Lebesgue 测度 $\mathcal L^m$；在任意欧氏空间中的 $m$ 维仿射平面上，它等于平面自身通过正交坐标得到的 $m$ 维体积。

**证明。** 直径为 $d$ 的非空有界盖片可装入各边长不超过 $d$ 的坐标盒，所以覆盖单位立方体的盖片都有 $\sum_j(\operatorname{diam}U_j)^m\ge1$，由 Lebesgue 外测度的次可加性得 $c_m\ge1$。反过来，用边长 $1/N$ 的 $N^m$ 个小立方体覆盖，费用为 $m^{m/2}$，而直径随 $N$ 趋于零，故 $c_m\le m^{m/2}$。

平移不改 Hausdorff 测度，整体伸缩 $r>0$ 使 $m$ 次测度乘以 $r^m$；两个结论都可通过来回变换覆盖直接得到。单位立方体的边界也有 $\mathcal H^m$ 测度零：每张面可用 $O(N^{m-1})$ 个直径 $O(N^{-1})$ 的盖片覆盖，总费用趋于零；$m=1$ 时边界只是两点。因此任一半开二进立方体的 $\mathscr H^m$ 测度恰是其边长的 $m$ 次方，与 $\mathcal L^m$ 相同。这些立方体生成 Borel $\sigma$ 代数，并且用可数个有限测度的立方体覆盖 $\mathbb R^m$；由测度唯一性，两者在所有 Borel 集上相等。最后，对平面内的集合，允许使用环境空间的盖片不改变费用：把每块盖片与平面相交，直径不会增大。从 $\mathbb R^m$ 保距地搬到平面也不改费用，故结论成立。
