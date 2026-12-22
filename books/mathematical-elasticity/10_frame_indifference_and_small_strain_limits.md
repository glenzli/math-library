# 第十章　有限变形里，怎样不把转动错认成应变

把一张印有方格的薄片平放，整体转过四十五度，边长和格角丝毫未变。若把新旧位置之差直接代入小应变公式，却会读出压缩。问题不是材料真的缩短了，而是有限转动不在小应变近似的范围内。本章先用形变梯度分开转动与伸长，再说明应力如何随观察坐标改变。最后把同一个非线性能量在静止状态展开，找回第二章熟悉的二次型。

## 10.1　左边的转动与右边的转动

设 $\varphi$ 是变形映射，$F=\nabla\varphi$，暂在 $\det F>0$ 的矩阵上定义能量密度 $W(F)$。记 $A:B=\operatorname{tr}(A^{\mathsf T}B)$，$|A|^2=A:A$。在变形之后再把整个物体转动，形变梯度变为 $RF$；改变参考态中的材料方向，则是右乘一个转动矩阵。

**定义 10.1（客观性与各向同性）。** 若对每个 $R\in SO(d)$ 都有 $W(RF)=W(F)$，称能量满足框架无关性，也称客观性。若还要求对每个 $Q\in SO(d)$ 有 $W(FQ)=W(F)$，则称材料在这里是各向同性的。客观性不要求右边的等式。

**定理 10.2（从形变梯度到伸长矩阵）。** 客观性等价于 $W(F)=\widehat W(C)$，其中 $C=F^{\mathsf T}F$，$\widehat W$ 定义在对称正定矩阵上。若材料还各向同性，$\widehat W(Q^{\mathsf T}CQ)=\widehat W(C)$，所以它只依赖 $C$ 的无序特征值。

**证明。** 令 $U=C^{1/2}$ 是对称正定根，取 $R=FU^{-1}$。由 $R^{\mathsf T}R=I$ 和 $\det R>0$ 可知 $R$ 是转动，且 $F=RU$。所以 $W(F)=W(U)$，定义 $\widehat W(C)=W(C^{1/2})$ 即得。反向用 $(RF)^{\mathsf T}(RF)=C$。右乘 $Q$ 将 $C$ 变为 $Q^{\mathsf T}CQ$；对称矩阵的正交特征基总能把一个基向量翻号改成正定向基，故用 $SO(d)$ 共轭已经足以归类同谱的对称正定矩阵。证毕。

**例 10.3（同一个材料，沿不同方向拉）。** $W(F)=|Fe_1|^2$ 满足客观性，因为左转保持向量长度。但平面中 $F=\operatorname{diag}(3,1)$ 时，右边乘四分之一圈的转动会把 $Fe_1$ 换成 $Fe_2$，能量从 $9$ 变为 $1$。这说明就算客观性成立，材料仍能分辨随参考态固定的方向。

## 10.2　Green 应变与应力的变化

写 $E=(C-I)/2$，并记 $\widetilde W(E)=\widehat W(I+2E)$。在对称矩阵空间用同一内积求梯度，定义 $S=D_E\widetilde W(E)$；它本身是对称矩阵。对 $F$ 求梯度得到第一 Piola 应力 $P=D_FW(F)$，使 $DW(F)[H]=P:H$。

**命题 10.4（链式法则）。** 对可微的 $\widetilde W$，有
$$
D_FE[H]=\tfrac12(H^{\mathsf T}F+F^{\mathsf T}H),\qquad
P=FS.
\tag{10.1}
$$
因此 $P(RF)=RP(F)$，而 $PF^{\mathsf T}=FSF^{\mathsf T}$ 对称。

**证明。** 将 $(F+tH)^{\mathsf T}(F+tH)$ 展开取 $t$ 的一次项。由 $S^{\mathsf T}=S$，$S:D_FE[H]=S:F^{\mathsf T}H=(FS):H$。由于左转不改变 $E$，它不改变 $S$，从而得到 $P$ 的转动规律；末式直接转置即可。证毕。

## 10.3　小应变是在静止状态附近展开

对固定矩阵 $G$，令 $F=I+hG$。记 $e(G)=(G+G^{\mathsf T})/2$，则精确等式是
$$
E=h\,e(G)+\tfrac12h^2G^{\mathsf T}G.
\tag{10.2}
$$
第二项正是小应变近似有意舍去的部分，不能在角度很大时再把它补成零。

**定理 10.5（无初应力时的线性化能量）。** 若 $\widetilde W$ 在 $0$ 附近二阶连续可微且 $D\widetilde W(0)=0$，则
$$
W(I+hG)=W(I)+\tfrac12h^2D^2\widetilde W(0)[e(G),e(G)]+o(h^2),
\qquad h\to0.
\tag{10.3}
$$
若初应力 $S_0=D\widetilde W(0)$ 非零，则右边还要加上 $h S_0:e(G)+\tfrac12h^2S_0:G^{\mathsf T}G$。

**证明。** 在 $E=0$ 对 $\widetilde W$ 做二阶 Taylor 展开，把 (10.2) 代入。线性项完整保留，两次 $E$ 相乘的二次项只需保留它们各自的一次项，其余是 $O(h^3)$；余项为 $o(h^2)$，因为 $E=O(h)$。由此两种情形同时得到。证毕。

**例 10.6（一份可算的模型）。** 在 $J=\det F>0$ 上取 $\mu>0,\lambda\ge0$，设
$$
W(F)=\frac{\mu}{2}\big(|F|^2-d-2\log J\big)
+\frac{\lambda}{2}(J-1)^2.
\tag{10.4}
$$
它客观且各向同性。若 $s_i>0$ 为 $F$ 的奇异值，则第一项中括号为 $\sum_i(s_i^2-1-2\log s_i)$。函数 $t-1-\log t$ 对 $t>0$ 非负且只在 $1$ 为零，因此 $W$ 恰在转动矩阵上取零。对 $F=I+hG$，Jacobi 公式给
$$
\frac{d}{dh}\log\det(I+hG)=\operatorname{tr}((I+hG)^{-1}G)
=\operatorname{tr}G-h\operatorname{tr}(G^2)+O(h^2).
$$
积分后用 $|G|^2+\operatorname{tr}(G^2)=2|e(G)|^2$，以及 $J-1=h\operatorname{tr}G+O(h^2)$，得到
$$
W(I+hG)=h^2\left(\mu|e(G)|^2+
\tfrac{\lambda}{2}(\operatorname{tr}e(G))^2\right)+O(h^3).
$$
这就是第二章中的 Lamé 二次能。对反对称 $K$，$\exp(hK)$ 是严格转动，应变恒为零；直线 $I+hK$ 只是它的一阶近似，通常还留下二阶伸长。连续体本构背景可参看 [Ciarlet 的超弹性教材章节](https://epubs.siam.org/doi/10.1137/1.9781611976786.ch4)。

## 先分清转动，再决定能否线性化

先检查一次变换乘在 $F$ 的哪一边，以免把观察框架与材料方向混在一起。Green 应变精确保留长度与夹角信息，小应变则是它绕单位矩阵的一阶项。若参考态带初应力，几何二阶项即使在小变形展开中也不能漏掉。下一章处理另一件事：给定有限变形能量，极小序列能否收敛成实际极小点。

## 习题

<div data-mb-exercise="ch10-ex01">

**10.1** 对平面矩阵 $F=\begin{pmatrix}0&-2\\3&0\end{pmatrix}$，求 $C,U,R$，验证 $F=RU$。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 判断 $W(F)=|Fe_1|^2/2$ 是否客观和各向同性，并用 $F=\operatorname{diag}(2,1)$ 给出数值反例。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 对 $F=I+\gamma e_1\otimes e_2$，求 $J$、有限 Green 应变以及 (10.4) 的能量。哪个分量在小应变中消失？

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 在平面取 $K=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。比较 $I+hK$ 与 $\exp(hK)$ 的能量，并求前者首个非零项。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 求 (10.4) 对 $F$ 的导数 $P$，并检查 $PF^{\mathsf T}$ 的对称性和 $F=I$ 的应力。

</div>

[习题解答](SOLUTIONS.md#第十章)
