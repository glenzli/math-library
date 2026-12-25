# 第二百三十七章 非正规 Arnoldi 特征值的 Ritz 残差与双侧信息

第181章的 Lanczos 残差适用于对称矩阵，第207章又用 Arnoldi 小矩阵计算了非对称指数作用。现在回到非正规特征值问题：Arnoldi 可以从低维压缩中提取近似特征对，但残差小并不足以自动认证真实谱距离。左特征向量或可靠的谱条件信息能够增强证书，前提是这些信息本身已被明确验证。

## 237.1 Arnoldi 压缩的 Ritz 对和一维残差

设 $A\in\mathbb C^{n\times n}$，从单位向量 $v_1$ 开始的精确 Arnoldi 递推在生成 $m$ 列后给

$$
AV_m=V_mH_m+h_{m+1,m}v_{m+1}e_m^T,\qquad
V_m^\ast V_m=I,\quad V_m^\ast v_{m+1}=0,\quad H_m=V_m^\ast AV_m .
$$

其中 $H_m$ 为上 Hessenberg 矩阵。如果末步提前终止（$h_{m+1,m}=0$），最后一项省略。设小矩阵 $H_m y=\theta y$，$\|y\|_2=1$，定义 Ritz 向量 $x=V_m y$。则 $x$ 为单位向量，且

$$
Ax-\theta x=h_{m+1,m}v_{m+1}e_m^T y,\qquad
\|Ax-\theta x\|_2=|h_{m+1,m}|\,|e_m^T y|.
$$

这给低维残差计算公式。若此前 Arnoldi 关系精确闭合，$AV_m=V_mH_m$，则每个小矩阵的精确特征对都对应原矩阵的精确特征对。但 Arnoldi 子空间不一定是全空间，仍可能遗漏其它特征值；非正规小矩阵也不一定存在一组完整的特征向量。

对实矩阵的复 Ritz 对，上述结论仍在复欧氏空间中成立。它说明候选特征值属于对应误差阈值的伪谱，具体的实际谱距离还要由下一节的信息认证。

## 237.2 何时可以把小残差转为真实谱距离

给单位向量 $x$ 和原残差 $r=Ax-\theta x$，第231章的秩一扰动构造给 $E=-rx^\ast$，使 $(A+E)x=\theta x$，$\|E\|_2=\|r\|_2$。因此 Ritz 残差是原矩阵非结构化复特征对的精确后向误差之一（单位范数向量下的最小绝对矩阵扰动）。

如果 $A$ 正规，$\operatorname{dist}(\theta,\sigma(A))\le\|r\|_2$。如果已认证 $A=Z\Lambda Z^{-1}$ 且 $\kappa_2(Z)\le K$，则第231章的 Bauer–Fike 界给

$$
\operatorname{dist}(\theta,\sigma(A))\le K\|r\|_2.
$$

若没有这些条件或其它真实谱信息，小残差一般只能说明后向准确性。例如 $A=\begin{pmatrix}0&M\\0&0\end{pmatrix}$、$M>0$，对候选 $\theta=1$，取 $x=(M,1)^T/\sqrt{M^2+1}$。此时 $r=(0,-1)^T/\sqrt{M^2+1}$，所以残差随 $M$ 增大而任意小，真实谱却只有0，其距离始终为1。这些计算解释了为何不能将对称 Lanczos 的谱距离界不加条件地照搬到非正规 Arnoldi 中。

## 237.3 左右方向的条件信息和双侧误差

如果真实特征值 $\lambda$ 的左特征向量 $w$ 已知，满足 $w^\ast A=\lambda w^\ast$，那么对任意候选向量 $x$、残差 $r=Ax-\theta x$，

$$
w^\ast r=(\lambda-\theta)w^\ast x .
$$

故若已认证 $|w^\ast x|\ge \nu>0$ 且 $\|w\|_2\le M_w$，则

$$
|\lambda-\theta|\le M_w\|r\|_2/\nu .
$$

这提供针对指定真实特征值的证书，但需要可靠的左特征向量及其重叠下界。用另一个未知精度的近似左向量直接代入该公式并不严谨。

若真实的右向量与左向量分别为 $v,w$，可能构造双侧商

$$
\rho(u,x)=\frac{u^\ast A x}{u^\ast x}
$$

其中 $u^\ast x\ne0$。写 $Ax_\ast=\lambda x_\ast$ 且令 $x_\ast=v$。由真实左右方程，

$$
u^\ast(A-\lambda I)x
=(u-w)^\ast(A-\lambda I)(x-v).
$$

所以

$$
|\rho(u,x)-\lambda|
\le
\frac{\|A-\lambda I\|_2\|u-w\|_2\|x-v\|_2}{|u^\ast x|}.
$$

该恒等式解释了为什么两侧向量都较准确时，双侧商能有乘积尺度的误差。然而当左、右方向近乎正交时，分母会很小；同时前向向量误差和分母的下界需要各自认证。这是一个有前提的加速机制而非无条件后验谱距离界。

## 237.4 浮点 Arnoldi 关系和小矩阵求解误差

实际保存的列矩阵 $V$ 和小矩阵 $H$ 可能不满足精确关系。若已经认证

$$
AV=VH+hv e_m^T+E,\quad
\|E\|_2\le\varepsilon,\quad \|v\|_2\le\nu,
$$

且 $V^\ast V$ 满足 $\|V^\ast V-I\|_2\le\zeta<1$，则对任意单位小向量 $y$，令小特征方程残差 $s=Hy-\theta y$，有

$$
A(Vy)-\theta Vy=Vs+hv e_m^Ty+Ey .
$$

由于 $\|V\|_2\le\sqrt{1+\zeta}$、$\|Vy\|_2\ge\sqrt{1-\zeta}$，对数学恢复的归一化向量 $x=Vy/\|Vy\|_2$，

$$
\|Ax-\theta x\|_2\le
\frac{\sqrt{1+\zeta}\,\|s\|_2+|h|\nu|e_m^Ty|+\varepsilon}{\sqrt{1-\zeta}} .
$$

若最后形成及归一化向量的实际舍入误差不包含其中，还需另行认证原方程残差或把这些误差计入。此式控制的是对原矩阵的实际后向误差；其余谱距离解释仍要满足第237.2或237.3节的条件。丢掉小方程残差、基关系误差或正交损失中的任何一项都可能误导最终验收。

## 习题

<div data-mb-exercise="ch237-ex01">

取 $A=\begin{pmatrix}2&1\\3&4\end{pmatrix}$，从 $v_1=e_1$ 执行一步 Arnoldi。求 $H_1$、Ritz 值及原残差，核对单分量公式。

</div>

<div data-mb-exercise="ch237-ex02">

取 $A=\begin{pmatrix}0&1000\\0&0\end{pmatrix}$，候选 $\theta=1$、$x=(1000,1)^T/\sqrt{1000001}$。求其后向误差与到真实谱的距离，说明两者数量级不同的原因。

</div>

<div data-mb-exercise="ch237-ex03">

已知原矩阵具有可对角化的谱基，并已认证其条件数不超过20；某单位 Ritz 向量原残差不超过0.0004。求真实谱距离的充分上界，并与正规情形比较。

</div>

<div data-mb-exercise="ch237-ex04">

若真实单位左特征向量 $w$ 对候选 $x$ 的重叠绝对值至少0.05，原残差范数至多 $10^{-4}$，求候选 $\theta$ 到对应真实特征值 $\lambda$ 的距离证书。若只知道一个未验证的近似左向量，它能直接给出同样证书吗？

</div>

<div data-mb-exercise="ch237-ex05">

已证浮点 Arnoldi 关系误差 $\varepsilon=10^{-5}$、$\zeta=0.01$、$\nu\le1$、$|h|\le0.1$、$|e_m^Ty|\le0.02$，小特征方程残差 $\|s\|_2\le10^{-4}$。计算归一化原 Ritz 向量的后向误差上界。

</div>

[本章习题解答](SOLUTIONS.md#第二百三十七章)
