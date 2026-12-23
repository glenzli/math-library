# 第十九章　函数观测可以有无限维，样本方差仍能衡量

一天的温度曲线，本来就不是一个固定长度的向量；网格加密之后，坐标个数还能继续增长。我们关心的是那些曲线的二阶矩在任意归一方向上估得有多准，不想让误差界随着画图网格的密度变坏。本章先在有限子空间里计算，再把网格或基底往外扩。对于少数范数特别大的曲线，还可以在估计时把它们置零，但必须把所丢掉的二阶矩当作偏差另算。

## 19.1　用投影定义从有限维到无限维的极限

设 $H$ 是可分实 Hilbert 空间，$x$ 是强可测随机向量，$\mathbb E\|x\|^2<\infty$。写 $(x\otimes x)u=\langle x,u\rangle x$，定义二阶矩算子 $\Sigma$ 由
$$
\langle u,\Sigma v\rangle=\mathbb E[\langle u,x\rangle\langle x,v\rangle]
$$
确定。它是有界正算子，且对任一正交基 $(e_j)$，用非负项的单调收敛可得
$$
\operatorname{tr}\Sigma=\sum_j\langle e_j,\Sigma e_j\rangle
=\mathbb E\sum_j|\langle e_j,x\rangle|^2=\mathbb E\|x\|^2.
\tag{19.1}
$$
因此它是迹类；若 $\Sigma\ne0$，$r_{\rm eff}(\Sigma)=\operatorname{tr}\Sigma/\|\Sigma\|_{\rm op}$ 有限。样本的二阶矩 $\widehat\Sigma=n^{-1}\sum_i x_i\otimes x_i$ 是有限秩算子。

**定理 19.1（Hilbert 二阶矩的有界样本界）。** 若 $x_i$ 独立同分布且 $\|x_i\|^2\le L$，$\Sigma\ne0$，则对任意 $\varepsilon>0$，
$$
\Pr\{\|\widehat\Sigma-\Sigma\|_{\rm op}\ge\varepsilon\}
\le 4r_{\rm eff}(\Sigma)\exp\!\left[
-\frac{n\varepsilon^2}{2L(\|\Sigma\|_{\rm op}+\varepsilon/3)}
\right].
\tag{19.2}
$$

**证明。** 令 $P_m$ 投影到前 $m$ 个基向量。将[上一章](18_intrinsic_dimension_matrix_bernstein.md)推论 18.3 用于 $P_mx_i$，其中二阶矩为 $\Sigma_m=P_m\Sigma P_m$，样本误差是 $P_m(\widehat\Sigma-\Sigma)P_m$；投影保持长度上界。对于有界自伴算子 $A$，$\|P_m A P_m\|_{\rm op}$ 是对该子空间的单位向量求 $\sup|\langle u,Au\rangle|$，随 $m$ 非减，并因这些空间的并稠密而趋于 $\|A\|_{\rm op}$。同时 $\operatorname{tr}\Sigma_m\uparrow\operatorname{tr}\Sigma$，故在 $\Sigma_m$ 非零后，有限维右界趋向所求右界。事件 $\{\|A\|_{\rm op}>\varepsilon\}$ 是各有限维严格超阈事件的递增并，因此对严格不等式可取极限。再将阈值从小于 $\varepsilon$ 的值升至 $\varepsilon$，概率由上连续性给同一个非严格上界。整个步骤用到了自伴算子的变分刻画，不需要声称 $P_m A P_m$ 在算子范数下趋近于任意 $A$。

## 19.2　有四阶矩时，用一个正算子记住大样本的影响

若没有确定的范数上界，不可直接把定理 19.1 的 $L$ 换成 $\mathbb E\|x\|^2$。设现在 $Q=\mathbb E\|x\|^4<\infty$，定义四阶方差代理
$$
V_4=\mathbb E[\|x\|^2(x\otimes x)],\qquad \operatorname{tr}V_4=Q.
$$
迹等式由 (19.1) 的同一计算得到。取阈值 $M>0$，对每条样本以 $x^{(M)}=x\mathbf1_{\{\|x\|\le M\}}$ 代替 $x$，并令
$$
\widehat\Sigma_M=n^{-1}\sum_i x_i^{(M)}\otimes x_i^{(M)},\qquad
\Sigma_M=\mathbb E(x^{(M)}\otimes x^{(M)}).
$$
也就是将过长的读数当作零向量，但仍除以原始次数 $n$；若改除以保留下来的次数，估计的目标也会改变。

**定理 19.2（截断误差的有限样本分解）。** 当 $V_4\ne0$，取 $0<\delta<1$、$z=\log(4r_{\rm eff}(V_4)/\delta)$。以至少 $1-\delta$ 的概率，
$$
\|\widehat\Sigma_M-\Sigma\|_{\rm op}\le
\sqrt{\frac{2\|V_4\|_{\rm op}z}{n}}+
\frac{2M^2z}{3n}+\frac{Q}{M^2}.
\tag{19.3}
$$
若使用已知的 $Q$ 来选 $M^2=\sqrt{3nQ/(2z)}$，则最后两项之和成为 $2\sqrt{2Qz/(3n)}$。这里的调节用总体量，不能在这些量未知时把它直接当成一条可执行的自适应规则。

**证明。** 首先，丢掉的二阶矩是正算子，故
$$
0\preceq \Sigma-\Sigma_M=\mathbb E[(x\otimes x)\mathbf1_{\{\|x\|>M\}}],
\qquad
\|\Sigma-\Sigma_M\|_{\rm op}\le\mathbb E[\|x\|^2\mathbf1_{\{\|x\|>M\}}]\le Q/M^2.
$$
其次，单项中心算子 $A=x^{(M)}\otimes x^{(M)}-\Sigma_M$ 的范数至多 $M^2$，且
$$
\mathbb E A^2=\mathbb E\!\left[(x^{(M)}\otimes x^{(M)})^2\right]-\Sigma_M^2
\preceq V_4 .
$$
对任意有限维投影 $P_m$，$(P_m A P_m)^2\preceq P_m A^2 P_m$：夹出的差为 $P_m A(I-P_m)A P_m$，为正半定。因此对投影误差可用代理 $nP_m V_4 P_m$。将 (18.2) 应用于这些投影，再按定理 19.1 的步骤取极限，得到
$$
\Pr\{\|\widehat\Sigma_M-\Sigma_M\|_{\rm op}\ge t\}
\le 4r_{\rm eff}(V_4)\exp\left[-\frac{nt^2}{2(\|V_4\|_{\rm op}+M^2t/3)}\right] .
$$
取 $t=\sqrt{2\|V_4\|_{\rm op}z/n}+2M^2z/(3n)$，将其平方展开，便知指数绝对值至少为 $z$。三角不等式加上偏差项得 (19.3)。最后的配平来自最小化 $aM^2+Q/M^2$，其中 $a=2z/(3n)>0$；两项相等时最小。若 $V_4=0$，则 $Q=0$、$x=0$ 几乎处处，所有误差为零。

这条界保留了决定最坏方向波动的 $\|V_4\|_{\rm op}$，但截断偏差的处理还付出整个四阶矩 $Q$。它并没有把仅有二阶矩的长尾数据变成有界数据，也不承诺达到某个更强的稳健估计的最优率；每一项都对应一个可以单独核对的来源。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1（真实秩无穷但有效秩为二）。** 在 $\ell^2$ 上，$x$ 等概率取 $e_j$ 或 $-e_j$ 的符号、编号 $j\ge1$ 的总概率为 $2^{-j}$。求二阶矩的谱范数、迹、秩和有效秩，写出定理 19.1 在本例的界。

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2（压缩的范数收敛，不是算子误差收敛）。** 令 $H=\ell^2$，$A=I$，$P_m$ 投影到前 $m$ 个坐标。求 $\|P_mAP_m\|_{\rm op}$ 和 $\|A-P_mAP_m\|_{\rm op}$，解释为什么证明 (19.2) 只需要第一个量。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3（截断偏差有方向）。** 在 $\mathbb R^2$ 以概率 $3/4$ 给 $x$ 取 $\pm e_1$、以概率 $1/4$ 取 $\pm3e_2$，每处均公平取符号。求 $\Sigma,V_4,Q$；当 $M=2$，算 $\Sigma_M$ 和二阶矩偏差的算子范数，并与 $Q/M^2$ 比较。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4（用数字练配平）。** 设 $Q=2$、$\|V_4\|_{\rm op}=1$、$n=300$，取尾参数 $z=3$（即取 $\delta=4r_{\rm eff}(V_4)e^{-3}$）。按 (19.3) 计算配平的 $M^2$ 和置信半径。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5（有限样本无法恢复所有方向）。** 若 $\Sigma$ 的前 $n+1$ 个特征值已按非增顺序排列，且 $\lambda_{n+1}(\Sigma)>0$，证明任意 $n$ 条观测的经验二阶矩都满足 $\|\widehat\Sigma-\Sigma\|_{\rm op}\ge\lambda_{n+1}(\Sigma)$。在练习 19.1 中，这给出多少下界？

</div>
