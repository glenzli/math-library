# 第十九章　用两次有噪梯度测量，给降维误差开一张证书

上一章把降维风险压到一张梯度二阶矩阵上，但很多模拟器并不直接返回精确梯度。它可能只给有噪的函数值，或者用有限步长算出一个导数近似。导数读数均值正确，也不意味着把它在原地平方后依然正确。本章先用同一点的两次独立读数抵消噪声造成的二阶偏差，再把抽样误差和有限差分偏差一道换成降维风险的上界。

## 19.1 二阶矩用两次读数，不用同一次读数的平方

沿用第十八章，记 $g(x)=\nabla f(x)$、$C=\mathbb E[g(X)g(X)^\top]$。独立抽入 $X_1,\ldots,X_n$。在每个 $X_i$ 上取一对向量读数 $G_i,H_i$，给定 $X_i$ 时独立，并且条件均值都是 $g(X_i)$；不同点之间的成对实验也独立同分布。令
$$
S_i=\tfrac12(G_iH_i^\top+H_iG_i^\top),\qquad
\widehat C=\frac1n\sum_i S_i.
$$
则 $\mathbb E(S_i\mid X_i)=g(X_i)g(X_i)^\top$，所以 $\widehat C$ 无偏。条件不相关已经足以得到交叉矩公式，但成对条件独立是容易执行的一种采样设计。若复用同一个读数 $G_i$，则 $\mathbb E(G_iG_i^\top\mid X_i)=g(X_i)g(X_i)^\top+\operatorname{Cov}(G_i\mid X_i)$，多出一张噪声协方差。它不一定只抬高全部特征值，而可能把方向也改掉。

单个 $S_i$ 可有负特征值，并不代表原梯度矩阵不是正半定。为了保留无偏性与容易解释的误差界，这里不要求先把负特征值截成零；选择子空间时，取对称矩阵 $\widehat C$ 的最大 $r$ 个特征值对应的方向即可。

## 19.2 从有界读数得到平方和误差界

记 Frobenius 范数为 $\|\cdot\|_{\rm F}$，假设每对读数满足 $\|G_i\|_2,\|H_i\|_2\le M$。界 $M$ 要来自实验设计或已知误差包络，不是看完样本以后取最大值再当成先验界。

**命题 19.1（梯度矩阵的一致误差事件）。** 对 $0<\delta<1$，以至少 $1-\delta$ 的概率，
$$
\|\widehat C-C\|_{\rm F}\le
\varepsilon=\frac{M^2}{\sqrt n}\big(1+\sqrt{2\log(1/\delta)}\big).
$$

**证明。** $\|S_i\|_{\rm F}\le M^2$，因为秩一矩阵的 Frobenius 范数等于两向量范数的乘积。独立中心项之间的期望内积为零，因此 $\mathbb E\|\widehat C-C\|_{\rm F}^2=n^{-1}(\mathbb E\|S_1\|_{\rm F}^2-\|C\|_{\rm F}^2)\le M^4/n$，其范数的期望至多 $M^2/\sqrt n$。

任换掉一对读数，$\|\widehat C-C\|_{\rm F}$ 至多改动 $2M^2/n$。按成对实验逐个揭示，为这个范数作条件期望鞅。给定之前的信息，每一步增量的可能区间长度至多 $2M^2/n$，因为将还未揭示的实验平均掉不会放大换一对的最大差。对各中心增量用 Hoeffding 引理并迭代条件期望，得到向上偏离期望 $t$ 的概率不超过 $\exp(-nt^2/(2M^4))$。取 $t=M^2\sqrt{2\log(1/\delta)/n}$ 即得。 $\square$

这个界没有把每一个矩阵元素分开校准。不过读数范数界 $M$ 本身可能随维数增长；公式并不承诺任意高维梯度都能以固定样本成本估准。

## 19.3 用同一个误差事件验收风险与方向

记 $P_*$ 是 $C$ 的前 $r$ 维特征投影，$\widehat P$ 是 $\widehat C$ 的前 $r$ 维特征投影，其中 $1\le r<d$。对于新的、独立的高斯输入，固定这次训练结果后，计算条件平均预测的理想误差 $R(\widehat P)$。记 $T_r=\sum_{j>r}\lambda_j(C)$ 为最佳梯度证书。

**命题 19.2（预测和子空间误差）。** 在 $\|\widehat C-C\|_{\rm F}\le\varepsilon$ 的事件上，
$$
R(\widehat P)\le
\min\left\{T_r+2\sqrt r\,\varepsilon,\space
\operatorname{tr}((I_d-\widehat P)\widehat C)+\sqrt{d-r}\,\varepsilon\right\}.
$$
若 $\Delta=\lambda_r(C)-\lambda_{r+1}(C)>0$，则还有 $\|\widehat P-P_*\|_{\rm F}\le2\varepsilon/\Delta$。

**证明。** 由第十八章，$R(\widehat P)\le\operatorname{tr}((I_d-\widehat P)C)$。带帽矩阵的迹用 Frobenius Cauchy–Schwarz 代替真值，代价至多 $\|I_d-\widehat P\|_{\rm F}\varepsilon=\sqrt{d-r}\,\varepsilon$，得第二个界。另一方面，$\widehat P$ 最大化 $\operatorname{tr}(P\widehat C)$，所以
$$
\operatorname{tr}((P_*-\widehat P)C)
\le\operatorname{tr}((P_*-\widehat P)(C-\widehat C))
\le\|\widehat P-P_*\|_{\rm F}\varepsilon .
$$
任意两个秩 $r$ 投影的距离也不超过各自范数相加的 $2\sqrt r$，得第一个界。

为得方向误差，取 $C$ 的正交特征基 $v_j$，写 $p_j=\|\widehat Pv_j\|^2$，逸出前 $r$ 维的质量为 $\nu=\sum_{j\le r}(1-p_j)=\sum_{j>r}p_j$。迹亏损至少是 $\lambda_r\nu-\lambda_{r+1}\nu=\Delta\nu$，而 $\|\widehat P-P_*\|_{\rm F}^2=2\nu$，由展开投影平方的迹可见。将其与上面的迹上界比较即可。 $\square$

谱隙很小会让方向误差的大界失去区分力，但预测风险证书仍然有效。还要分开训练好的代理函数的误差：若没有准确计算 $\mathbb E[f(X)\mid\widehat PX]$，它与代理函数的均方差要另加，不能把上述证书当成端到端的拟合误差。

## 19.4 有限差分不是精确梯度时，偏差另记

设用关于第 $j$ 个坐标的中心差分，步长 $h>0$，其无噪目标
$$
(g_h(x))_j=\frac{f(x+he_j)-f(x-he_j)}{2h}.
$$
若所有坐标三阶导数满足 $|\partial_j^3 f|\le B_3$，两端泰勒展开给 $\|g_h(x)-g(x)\|_2\le b_h=\sqrt d\,B_3 h^2/6$。当 $\|g(x)\|\le B_1$ 时，
$\|C_h-C\|_{\rm F}\le 2B_1 b_h+b_h^2$，其中 $C_h=\mathbb E[g_h(X)g_h(X)^\top]$；把 $g_h$ 写作 $g+e$ 后逐项应用秩一范数公式即可。

若每次函数值读数误差条件均值为零、绝对值至多 $B_0$，用两套互相独立的观测形成 $G_i,H_i$，它们条件均值现在是 $g_h(X_i)$，向量范数上界可取 $M_h=B_1+b_h+\sqrt d\,B_0/h$。命题 19.1 可用于 $\|\widehat C-C_h\|_{\rm F}$，再加 $2B_1b_h+b_h^2$ 后代进命题 19.2。也就是说，配对去掉了测量噪声平方的偏差，却没有去掉差分步长的偏差。在固定维度、固定置信度且 $B_0>0$ 时，这个界的两类主项分别随 $h^2$ 和 $h^{-2}n^{-1/2}$ 变化，$h$ 取 $n^{-1/8}$ 同阶可得 $O(n^{-1/4})$ 的上界。这是给定证书的平衡，不是说不能设计更快的测量方案。主动子空间的其他 Monte Carlo 误差界可参见 [Constantine 与 Gleich](https://arxiv.org/abs/1408.0545)。

## 习题

[查看本章题解](SOLUTIONS.md#第十九章)

<div data-mb-exercise="ch19-ex01">

**练习 19.1。** 梯度恒为 $(1,0)^\top$，每次第二坐标有独立的等概率噪声 $\pm2$。写出成对矩阵的所有取值，算其期望，并与复用一次读数构成的矩阵期望比较。成对矩阵是否可能出现负特征值？

</div>

<div data-mb-exercise="ch19-ex02">

**练习 19.2。** 已知读数范数最多为 $3$，取 $n=10000,\delta=0.05,d=4,r=2$。若估计矩阵的两个弃置特征值之和为 $0.12$，算出独立新输入的理想降维误差证书。

</div>

<div data-mb-exercise="ch19-ex03">

**练习 19.3。** $C=\operatorname{diag}(5,4,1)$，保留维数为一。设估计方向在 $e_1,e_3$ 平面中与 $e_1$ 夹角为 $\vartheta$。计算迹亏损、谱隙与投影误差，并比较命题 19.2 用谱隙给的下界是否正好达到。

</div>

<div data-mb-exercise="ch19-ex04">

**练习 19.4。** 令 $d=1,f(x)=\sin x,X\sim N(0,1)$。直接算中央差分 $g_h$ 与 $C_h$，给出相对于 $C$ 的小步长相对偏差。再说明无偏成对策略拟合的是哪个量。

</div>

<div data-mb-exercise="ch19-ex05">

**练习 19.5。** $d=3,r=1$，某次拟合的 $\widehat C=\operatorname{diag}(2,-0.1,-0.3)$，给出的 Frobenius 误差界是 $0.4$。计算可读出的风险上界。若有人宣称在同一结果上能够保证误差至多 $0.2$，找出一个与原矩阵正半定性直接矛盾的证据。

</div>
