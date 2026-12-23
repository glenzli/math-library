# 第十四章　一个能量矩阵，怎样认证所有时刻的衰减

矩阵指数可以在若干时刻算得很准，却不能单凭这些抽查证明以后也永远不会长大。非正规矩阵尤其容易让人误判：它的特征值都在左半平面，某些初态的普通长度却可能先增后减。与其一个时刻接一个时刻地计算，可以尝试找另一种衡量长度的方法；如果这个长度的平方沿方程处处下降，一份矩阵不等式就能覆盖整个未来。本章还会解释，数值求到的候选能量矩阵即使有残差，只要余量足够，仍可以成为严格证书。

## 14.1 一条二次型不等式覆盖所有轨迹

设实方阵 $A$，$P$ 为实对称正定矩阵。记 $\|x\|_P=\sqrt{x^\mathsf T P x}$，并用 $\preceq$ 表示对称矩阵的二次型次序。

**命题 14.1（Lyapunov 衰减证书）。** 若
$$
A^\mathsf T P+P A\preceq -2\alpha P,\qquad \alpha>0,
$$
则每个 $\dot x=Ax$ 的解在 $t\ge0$ 满足
$$
\|x(t)\|_P\le e^{-\alpha t}\|x(0)\|_P .
$$
如果已验证 $pI\preceq P\preceq MI$（$p>0$），还得到
$$
\|e^{tA}\|_2\le\sqrt{M/p}\,e^{-\alpha t}.
$$

**证明。** 沿解求导得
$$
\frac d{dt}(x^\mathsf T P x)=x^\mathsf T(A^\mathsf T P+P A)x
\le -2\alpha x^\mathsf T P x .
$$
乘积分因子 $e^{2\alpha t}$ 并积分，再开平方。用 $\sqrt p\|x\|_2\le\|x\|_P\le\sqrt M\|x\|_2$ 转换，即得第二式。$\sqrt{M/p}$ 不应在 Euclidean 范数下随意删去；它容许某些向量一开始暂时放大。

## 14.2 候选矩阵不必精确解方程，残差要足够小

常用做法是先近似解 $A^\mathsf T P+P A=-Q$，其中 $Q$ 是给定的正定矩阵。一个小的求解残差不自动保证候选 $P$ 正定，也不自动决定衰减率；必须分别核对。

**定理 14.2（Lyapunov 方程的残差验收）。** 对实对称候选 $P,Q$，若已经验证
$$
0<pI\preceq P\preceq MI,\qquad Q\succeq qI,\qquad
\|A^\mathsf T P+PA+Q\|_2\le r<q ,
$$
则命题 14.1 成立，并可取 $\alpha=(q-r)/(2M)$。

**证明。** 记对称残差为 $E$，则 $E\preceq rI$，故
$$
A^\mathsf T P+P A=-Q+E
\preceq-(q-r)I\preceq-\frac{q-r}{M}P .
$$
最后一条使用 $P\preceq MI$ 时需留意乘的是负数。得到所需不等式后，用命题 14.1。整个论证不需要知道一个精确的 Lyapunov 方程解，也不需要把 $A$ 数值对角化。

对对称矩阵，绝对行和的最大值是二范数的上界，逐行 Gershgorin 可认证 $P,Q$ 的粗略谱上下界。不够紧时也可用[第十章](10_definite_pencils_and_inertia_certificates.md)介绍的惯性证据认证 $P-pI,MI-P,Q-qI$ 的正定。实际浮点计算中，可由外舍入区间生成这些界；在已给出 $r$ 的问题里，$r\ge q$ 只说明这张证书失败，不等于已经发现不稳定。

**例 14.3（稳定但可以在普通长度中暂时放大）。** 取 $A=\left(\begin{smallmatrix}-1&K\\0&-1\end{smallmatrix}\right)$。若 $K>2$，单位初值 $(1,1)^\mathsf T/\sqrt2$ 的 $\|x(t)\|_2^2$ 在零时刻的导数为 $K-2>0$。不过取
$$
P=\begin{pmatrix}1/2&K/4\\K/4&1/2+K^2/4\end{pmatrix}
$$
可验 $P\succ0$、$A^\mathsf T P+P A=-I$，故它在这个能量度量下始终衰减。两种范数记录的是不同的长度，并没有矛盾。

## 14.3 将证书用于受扰方程和近似轨迹

**命题 14.4（鲁棒余量与轨迹缺陷）。** 在命题 14.1 的条件下，若 $\dot x=(A+\Delta(t))x$，且 $\|P^{1/2}\Delta(t)P^{-1/2}\|_2\le d(t)$，其中 $d\ge0$ 局部可积，则
$$
\|x(t)\|_P\le \exp\left(-\alpha t+\int_0^t d(s)\,ds\right)\|x(0)\|_P.
$$
另设 $y$ 是 $\dot x=Ax$ 的绝对连续近似轨迹，缺陷 $g=y'-Ay$ 可积，则
$$
\|y(t)-x(t)\|_P\le
e^{-\alpha t}\|y(0)-x(0)\|_P+
\int_0^t e^{-\alpha(t-s)}\|g(s)\|_P\,ds .
$$

**证明。** 对第一式，扰动对能量导数的贡献为 $2(P^{1/2}x)^\mathsf T(P^{1/2}\Delta P^{-1/2})(P^{1/2}x)$，不超过 $2d(t)\|x\|_P^2$。和无扰项相加再积分即可。对第二式，误差满足 $\dot e=Ae+g$，常系数的变分公式给 $e(t)=e^{tA}e(0)+\int_0^t e^{(t-s)A}g(s)ds$；将命题 14.1 用在各次传播上取范数，得到所列界。这个缺陷预算比只看有限次采样更强：若所有时刻 $\|g(s)\|_P\le\eta$，历史误差的积分贡献最多为 $\eta/\alpha$，不会随计算时长无限积累。

这些证书与[第十三章](13_certified_exponential_and_scaling_squaring.md)互补：前者说明全时段传播的大小，后者给在特定时刻实际需要的矩阵值。更一般的矩阵不等式框架可见 [Boyd 等人的原著](https://web.stanford.edu/~boyd/papers/pdf/LMI_sys_ctrl.pdf)。

## 习题

<div data-mb-exercise="ch14-ex01">

**习题 14.1。** 对 $A=\left(\begin{smallmatrix}-2&3\\0&-2\end{smallmatrix}\right)$，取 $P=I$，求这个证书能给的最大 $\alpha$。说明为什么不能在同一个 $P$ 的不等式中直接用特征值实部给 $\alpha=2$。

</div>

<div data-mb-exercise="ch14-ex02">

**习题 14.2。** 某已验证候选满足 $P=\operatorname{diag}(1,2)$、$Q=\operatorname{diag}(3,4)$、残差二范数至多 $1/2$。用定理 14.2 给出一个明确的 Euclidean 指数衰减式。

</div>

<div data-mb-exercise="ch14-ex03">

**习题 14.3。** 例 14.3 取 $K=4$。写出 $P$，核对主子式与 Lyapunov 方程；用 $\lambda_{\max}(P)\le\operatorname{tr}P$ 和 $\lambda_{\min}(P)\ge\det(P)/\operatorname{tr}P$ 给出不依赖数值特征值求解的具体上下界及衰减证书。

</div>

<div data-mb-exercise="ch14-ex04">

**习题 14.4。** 若扰动只知 $\|\Delta(t)\|_2\le\delta(t)$，根据已验证的 $p,M$ 给出 $d(t)$ 的一个取法。若该取法给 $d(t)=2\alpha$ 在 $0\le t\le T_0$、其后为零，分别写出早期与晚期的界。

</div>

<div data-mb-exercise="ch14-ex05">

**习题 14.5。** 若近似轨迹缺陷满足 $\|g(s)\|_P\le\eta$，给出误差的显式随时间界，并找一个恒定缺陷的一维例子，在初始误差为零时达到该式。

</div>
