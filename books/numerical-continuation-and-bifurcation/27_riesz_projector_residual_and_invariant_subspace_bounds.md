# 第二十七章　已经核准谱簇的重数，怎样认证稳定与不稳定子空间的位置

上一章建立了在矩阵误差界下保持轮廓内代数根数的结论。可是延拓或分岔分析常常还要知道这些乘子对应的整体不变子空间：比如要区分稳定方向、改变中的临界方向以及其它乘子块。对于非正规矩阵，单根本征向量可能难以稳定识别，甚至不存在一组完整本征向量。轮廓积分定义的 Riesz 投影则能够将一个整谱簇的广义特征空间作为整体，并对该投影的扰动给出直接界。

## 27.1　轮廓积分到底投向什么空间

设 $M$ 为有限复方阵，$\Gamma$ 为一条分段光滑、简单正向闭合曲线，不与 $M$ 的谱相交。定义
$$
 P_\Gamma(M)=\frac1{2\pi i}
           \oint_\Gamma (zI-M)^{-1}dz.
 \tag{27.1}
$$
该式的值为矩阵积分，对每个矩阵条目沿轮廓积分。

**定理 27.1（Riesz 投影的谱空间）。** 矩阵 $P_\Gamma(M)$ 是幂等算子，与 $M$ 交换；其像为所有在轮廓内部的特征值的广义特征空间之直和，核为轮廓外部广义特征空间的直和。因此秩等于内部代数根数。

**证明。** 对复方阵采用有限维 Jordan 标准形，在一个 Jordan 块 $J=\lambda I+N$ 上，$N^q=0$，故
$$
 (zI-J)^{-1}=\sum_{j=0}^{q-1}
                         \frac{N^j}{(z-\lambda)^{j+1}}.
$$
若 $\lambda$ 在轮廓内，根据留数定理只有 $j=0$ 的项积分除以 $2\pi i$ 得单位块，$j\ge1$ 的高阶极点项积分为零。若 $\lambda$ 在轮廓外，所有项积分均零。因此在 Jordan 坐标中，(27.1) 正是对内部块的单位、对外部块的零的对角块矩阵；作原相似变换即得全部结论。$\square$

一般 $P_\Gamma(M)\ne P_\Gamma(M)^*$；这意味着它并不一定是 Euclidean 正交投影。其像与核虽为直和，却可能组成很小的夹角。下一节用轮廓逆界控制它的变化，避免把它当作非正规情形仍自动具有范数一的正交投影。

## 27.2　从轮廓最小奇异值界得到投影误差

继续用上一章 $\|M-\widehat M\|_2\le\delta$ 与 $\gamma=\inf_{z\in\Gamma}\sigma_{\min}(zI-\widehat M)>\delta$。记 $\widehat P=P_\Gamma(\widehat M)$、$P=P_\Gamma(M)$。当 $\Gamma$ 为一般简单闭合分段光滑轮廓时，用 $\ell(\Gamma)$ 表示总弧长。

**定理 27.2（Riesz 投影误差证书）。** 在上述条件下，
$$
 \|P-\widehat P\|_2\le
    \frac{\ell(\Gamma)}{2\pi}\frac{\delta}{\gamma(\gamma-\delta)} .
 \tag{27.2}
$$
特别若 $\Gamma$ 是半径 $R$ 的圆，前面的几何因子就为 $R$。同时 $\operatorname{rank}P=\operatorname{rank}\widehat P$。

**证明。** 秩相等由定理26.1与定理27.1。对 $z\in\Gamma$，上一章的扰动估计给真实矩阵的最小奇异值不小于 $\gamma-\delta$，故
$$
 \|(\,zI-\widehat M\,)^{-1}\|_2\le\gamma^{-1},
 \qquad \|(\,zI-M\,)^{-1}\|_2\le(\gamma-\delta)^{-1}.
$$
矩阵逆差恒等式直接给
$$
 (zI-M)^{-1}-(zI-\widehat M)^{-1}
   =(zI-M)^{-1}(M-\widehat M)(zI-\widehat M)^{-1}.
$$
因而其范数不超过 $\delta/[\gamma(\gamma-\delta)]$，代入两个投影的积分差，以积分范数不超过范数积分再乘除 $2\pi$ 即得到 (27.2)。$\square$

这是一条直接使用矩阵误差与分离轮廓的界。它不要求谱簇中的各个乘子彼此分离，也不要求存在条件良好的本征向量矩阵。若轮廓离谱很近或经过伪谱的近奇异区，$\gamma$ 变小，则该证书会自动变差。

## 27.3　从斜投影的误差转成子空间距离

对非零子空间 $E,\widehat E$，记其有向距离
$$
 d(E,\widehat E)=\sup_{x\in E,\ \|x\|_2=1}
                             \inf_{y\in\widehat E}\|x-y\|_2.
$$
若源空间为零，取此有向距离为零。两个有向距离的最大值为对称间隙距离。

**命题 27.3（整体谱簇子空间的间隙界）。** 记 $E=\operatorname{im}P,\widehat E=\operatorname{im}\widehat P$。则
$$
 \max\{d(E,\widehat E),d(\widehat E,E)\}
                     \le\|P-\widehat P\|_2 .
 \tag{27.3}
$$
对两者的核空间也有同一上界。

**证明。** 对任意 $x\in E$ 的单位向量有 $Px=x$；取 $\widehat y=\widehat P x\in\widehat E$，则
$$
 \inf_{y\in\widehat E}\|x-y\|_2
      \le\|x-\widehat P x\|_2
      =\|(P-\widehat P)x\|_2
      \le\|P-\widehat P\|_2.
$$
交换 $P,\widehat P$ 即得到反向界，零空间的约定亦相容。因为核空间分别为 $\operatorname{im}(I-P)$ 与 $\operatorname{im}(I-\widehat P)$，使用相同论证即可得到第二个结论。$\square$

这个证明只把 $\widehat Px$ 当作一个可行候选向量，并不要求它是到 $\widehat E$ 的欧氏最近点。所以即使 $P,\widehat P$ 都不是正交投影，界仍正确。对在实参数下的实际返回矩阵，如果 $M,\widehat M$ 均为实矩阵，$\Gamma$ 的内部关于复共轭对称，则广义特征空间的内外直和各自对共轭封闭。因此相应投影与共轭交换，矩阵为实。由此也可在真实的实状态空间中使用上述子空间距离，而无需将其中的非实乘子误当作独立的实维数之外的方向。

## 27.4　沿参数支如何连续地跟踪整体谱空间

取一个参数区间 $J=[a,b]$。若 $s\mapsto M(s)$ 为 $C^1$ 矩阵曲线，且对同一个轮廓 $\Gamma$ 有
$$
 \sigma_{\min}(zI-M(s))\ge\gamma_0>0
   \quad\text{对所有 }s\in J,\ z\in\Gamma,\qquad
 \sup_{s\in J}\|M'(s)\|_2\le B ,
 \tag{27.4}
$$
记 $P(s)=P_\Gamma(M(s))$。

**定理 27.4（谱投影的参数变化界）。** 在 (27.4) 下，$P(s)$ 为 $C^1$ 曲线，并且
$$
 P'(s)=\frac1{2\pi i}\oint_\Gamma
         (zI-M(s))^{-1}M'(s)(zI-M(s))^{-1}dz ,
 \qquad
 \|P'(s)\|_2\le\frac{\ell(\Gamma)B}{2\pi\gamma_0^2}.
 \tag{27.5}
$$
于是对任意 $s,t\in J$，
$$
 \|P(s)-P(t)\|_2
          \le \frac{\ell(\Gamma)B}{2\pi\gamma_0^2}|s-t| .
 \tag{27.6}
$$
每个 $s$ 上的投影秩都相同。

**证明。** 由 (27.4) 知轮廓上逆矩阵以 $\gamma_0^{-1}$ 一致控制。将恒等式 $(zI-M(s))^{-1}(zI-M(s))=I$ 对 $s$ 求导，得逆矩阵导数正是 (27.5) 的被积矩阵；因连续性和在紧参数区间、紧轮廓上的统一范数界，可在积分下逐项求导，得第一等式。对范数用 $\gamma_0^{-2}B$ 界并积分弧长即得第二式。再从 $t$ 到 $s$ 积分 $P'$ 给 (27.6)。秩为内部特征值总重数，连续参数过程中轮廓无谱，由定理26.1的同伦计数论证知其不变。$\square$

例如同时追踪一个含多个乘子的临界谱簇时，簇中两根可能互相交换或成为重根，而整体投影仍按 (27.6) 稳定变化。若某一乘子逼近轮廓，该证明依赖的 $\gamma_0$ 可能变得很小，需要重新选择轮廓或缩短参数区间。仅仅某条近似特征值图变得陡峭，不一定意味着整体不变子空间真的剧烈变化。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　一个明显不正交的投影。** 取 $M=\begin{pmatrix}1/2&1\\0&2\end{pmatrix}$，轮廓为单位圆，直接求 $P_\Gamma(M)$，并验证它幂等但不自伴。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　谱投影距离的数值界。** 取单位圆，$\delta=0.01,\gamma\ge0.25$，用 (27.2) 给一个投影误差上界，并给真实与近似内部谱子空间的对称间隙上界。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　内部 Jordan 块不会丢掉广义向量。** 取 $M=\operatorname{diag}(J,2)$，其中 $J=\begin{pmatrix}1/2&1\\0&1/2\end{pmatrix}$，轮廓为单位圆。直接在 Jordan 块上积分求投影，解释为什么内部根数为二，即使只有一条普通特征向量。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　沿参数支的尺度控制。** 假设 (27.4) 已认证，轮廓为半径 $R=1$ 的圆，并且 $\gamma_0\ge1/5$、$B\le2$。求 (27.6) 的 Lipschitz 上界，以及当 $|s-t|\le10^{-3}$ 时的投影差上界。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　非正规耦合使投影范数增长。** 对 $M=\begin{pmatrix}a&K\\0&b\end{pmatrix}$，其中 $|a|<1<|b|$ 且 $a,b,K$ 为实数。求单位圆内部的 Riesz 投影，并计算其 Euclidean 算子范数；说明即使谱间隔 $|b-a|$ 固定，它也不必统一有界。

</div>

[查看本章题解](SOLUTIONS.md#第二十七章)
