# #h-5e2fbd357bc1697a 配对纤维内的最小秩退化

教材来源为 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 的 `books/invariant-theory/10_general_linear_matrix_pairs_and_closed_orbits.md` 第 38–47 行。本页对应定理 10.3 的退化与轨道闭包包含分项。

命题 #h-099e827024549cb3（配对纤维内的最小秩退化）：令 $A:U\to V$、$B:V\to W$ 为有限维复向量空间之间的线性映射，令 $C=B\circ A$。存在仿射参数族 $A(t)=A_0+tA_1$、$B(t)=B_0+tB_1$，对每个 $t\ne0$ 均有内部换基 $g_t:V\to V$，满足 $g_tA=A(t)$ 及 $Bg_t^{-1}=B(t)$。对所有 $t$ 有 $B(t)A(t)=C$，且 $\operatorname{rank}A(0)=\operatorname{rank}B(0)=\operatorname{rank}C$。因而 $(A(0),B(0))$ 属于原矩阵对轨道的 Zariski 闭包。

证明：在 $\operatorname{im}A$ 中为 $T=\operatorname{im}A\cap\ker B$ 取补空间 $S$，并在 $V$ 中为 $\operatorname{im}A$ 取补空间 $Z$。按 $V=S\oplus T\oplus Z$ 分解，定义 $A(t)=(A_S,tA_T,0)^{\mathsf T}$、$B(t)=(B_S,0,tB_Z)$。当 $t\ne0$ 时，$g_t$ 在三块上分别乘 $1,t,t^{-1}$，所以得到两条换基等式。对所有 $t$，复合等于 $B_S A_S=C$。由于 $U\to\operatorname{im}A$ 满射，$A_S$ 满射到 $S$。又因 $B_S$ 单射，$S$ 的维数等于 $C$ 的秩，零点处两因子均有此秩。

矩阵项在 $t$ 中都是仿射多项式。若一个坐标多项式在原矩阵对的整个轨道上消失，其沿这条路径所得的一元多项式就在所有非零复参数处消失，从而恒为零。故它也在 $t=0$ 的矩阵对处消失。由消失理想给出的零点集刻画，零点属于原轨道的 Zariski 闭包。
