# 第九十一章 Tseng FBF 的局部 Lipschitz 回溯与非全局光滑包含

第88章的 FBF 分裂使用预先给定的全局 Lipschitz 常数来选步长。但在不少单调包含中，映射只在有界区域内 Lipschitz，甚至这个局部常数也不宜事先估计。本章以实际计算的两点映射差为步长验收条件，证明每轮回溯有限结束，并由 Fejér 距离控制反推出一个沿迭代统一的正步长下界。因此不需要全局 Lipschitz 假设也可建立收敛和有限步证书。

## 91.1 局部步长验收

设 $f:\mathbb R^d\to(-\infty,\infty]$ 恰当下半连续凸，$B:\mathbb R^d\to\mathbb R^d$ 单调且局部 Lipschitz，并假定 $0\in\partial f(x_*)+B(x_*)$ 有解。固定最大尝试步长 $\bar\gamma>0$、回溯比例 $\rho\in(0,1)$ 和验收常数 $\theta\in(0,1)$。

给定 $x^k$，依次尝试 $\gamma=\bar\gamma,\rho\bar\gamma,\rho^2\bar\gamma,\ldots$，计算

$$
y(\gamma)=\operatorname{prox}_{\gamma f}(x^k-\gamma B(x^k)).
$$

若满足

$$
\gamma\|B(y(\gamma))-B(x^k)\|\le\theta\|y(\gamma)-x^k\|,
$$

即验收该步长为 $\gamma_k$，置 $y^k=y(\gamma_k)$ 并更新

$$
x^{k+1}=y^k-\gamma_k(B(y^k)-B(x^k)).
$$

若 $y(\gamma)=x^k$，则由近端最优性可知 $-B(x^k)\in\partial f(x^k)$，已找到精确解，可终止或继续保持该点不变。此验收条件只比较两次映射值，无须外部给定 Lipschitz 常数。一般每次拒绝都要重新计算近端点及其映射值，故适合追求可验证局部步长，而非保证每轮恰好两次映射评价。

## 91.2 回溯有限终止与步长统一下界

**引理（试探点有界）。** 对固定的任意解 $x_*$，若当前点 $x$ 在有界集合内，则所有 $0<\gamma\le\bar\gamma$ 的近端试探点 $y(\gamma)$ 处于同一个有界集合内。

**证明。** 因为 $-B(x_*)\in\partial f(x_*)$，对所有 $\gamma>0$，有 $x_*=\operatorname{prox}_{\gamma f}(x_*-\gamma B(x_*))$。近端非扩张性给

$$
\|y(\gamma)-x_*\|
\le\|x-x_*-\gamma(B(x)-B(x_*))\|
\le\|x-x_*\|+\bar\gamma\|B(x)-B(x_*)\|.
$$

$B$ 连续，在任意包含当前点的紧闭球上有界，而这里维数有限，故右侧有统一上界。引理成立。

对固定 $x$，由引理取一个含 $x$ 及所有试探点的闭球。局部 Lipschitz 映射在该球上具有统一 Lipschitz 常数 $L_{\rm loc}<\infty$：取球的有限个局部 Lipschitz 开邻域覆盖，取这些局部常数的最大值；由紧性存在 Lebesgue 数，任意足够短的线段小段包含在一个覆盖邻域内。沿球中两点间线段细分并累加即给全球统一常数。可按需把常数放大为正值。

因此每当尝试步长 $\gamma\le\theta/L_{\rm loc}$ 时，必然验收，回溯有限结束。但这个论证暂时可能给随迭代而变的 $L_{\rm loc}$。下一节使用距离下降保证所有迭代点同时位于同一个紧球，从而可对全部轮次使用相同的局部上界。

## 91.3 局部验收导出的收敛

对已验收的一步写 $x,y,x^+,\gamma$。定义

$$
v=(x-y)/\gamma-B(x)+B(y)\in\partial f(y)+B(y),
\qquad x-x^+=\gamma v.
$$

以上归属由近端最优性直接得出，不使用 Lipschitz 常数。由第88.2节的平方距离恒等式，并以验收式 $\|x^+-y\|\le\theta\|x-y\|$ 代入，对任意 $z\in\operatorname{dom}f$，

$$
2\gamma[f(y)-f(z)+\langle B(y),y-z\rangle]
\le \|x-z\|^2-\|x^+-z\|^2-(1-\theta^2)\|x-y\|^2.
$$

取解 $z=x_*$，方括号非负，得

$$
\|x^{k+1}-x_*\|^2+(1-\theta^2)\|x^k-y^k\|^2
\le\|x^k-x_*\|^2 .
$$

因此全部 $x^k$ 位于以 $x_*$ 为中心半径 $\|x^0-x_*\|$ 的闭球，且

$$
\sum_{k\ge0}\|x^k-y^k\|^2\le Q:=\frac{\|x^0-x_*\|^2}{1-\theta^2}.
$$

再由第91.2节的试探点引理，所有轮次的全部试探点也在同一个紧球内。取含所有这些点的闭球上 $B$ 的 Lipschitz 常数 $L_0>0$，由每轮从 $\bar\gamma$ 开始取几何序列并且 $\gamma\le\theta/L_0$ 必验收，可得

$$
\gamma_k\ge\gamma_{\min}:=\min(\bar\gamma,\rho\theta/L_0)>0.
$$

更确切地，如果 $\bar\gamma$ 不超过临界值则直接验收；否则首个不大于临界值的几何步长大于或等于 $\rho$ 倍临界值，而实际可以更早验收。显然不需要计算 $L_0$ 才能执行算法。

真实残差由验收式给

$$
\|v^k\|\le\frac{1+\theta}{\gamma_k}\|x^k-y^k\|\le
\frac{1+\theta}{\gamma_{\min}}\|x^k-y^k\|\longrightarrow0.
$$

**定理（局部 Lipschitz FBF 的全序列收敛）。** 以上回溯规则产生的 $x^k,y^k$ 收敛至同一个包含解。

**证明。** 各轮回溯有限结束已证明。由距离下降，$x^k$ 有聚点 $\bar x$，选收敛子列 $x^{k_j}\to\bar x$。因 $x^k-y^k\to0$，有 $y^{k_j}\to\bar x$。真实残差 $v^{k_j}\to0$，从而 $v^{k_j}-B(y^{k_j})\in\partial f(y^{k_j})$ 趋于 $-B(\bar x)$。由次梯度闭图性得 $\bar x$ 为解。对这一个解也能使用上述距离下降，因此 $\|x^k-\bar x\|$ 非增，且有子列趋零，从而全序列趋零；$y^k$ 同样收敛。这个论证避免了先假定变化步长有唯一极限。

## 91.4 残差、加权遍历间隙及强单调率

对前 $N$ 步，最小真实残差具有直接上界

$$
\min_{0\le k<N}\|v^k\|\le
\frac{1+\theta}{\gamma_{\min}}
\frac{\|x^0-x_*\|}{\sqrt{(1-\theta^2)N}}.
$$

定义加权平均 $\bar y_N=(\sum_{k=0}^{N-1}\gamma_k y^k)/\sum_{k=0}^{N-1}\gamma_k$。对任意 $z\in\operatorname{dom}f$，以 $B$ 的单调性把核心式左边 $B(y^k)$ 替成 $B(z)$，并对 $k$ 求和、利用凸性，得到

$$
f(\bar y_N)-f(z)+\langle B(z),\bar y_N-z\rangle
\le\frac{\|x^0-z\|^2}{2\sum_{k<N}\gamma_k}
\le\frac{\|x^0-z\|^2}{2N\gamma_{\min}}.
$$

这个平均使用实际验收步长，而非简单平均；它自然与累加不等式匹配。对有界比较域取上确界则仍为 $O(1/N)$。

进一步若整个复合算子 $\partial f+B$ 为 $\mu$-强单调（$\mu>0$），则 $\langle v,y-x_*\rangle\ge\mu\|y-x_*\|^2$。用平方距离恒等式直接得

$$
\|x^{k+1}-x_*\|^2
\le\|x^k-x_*\|^2-(1-\theta^2)\|x^k-y^k\|^2-2\gamma_{\min}\mu\|y^k-x_*\|^2 .
$$

由 $\|x^k-x_*\|^2\le2\|x^k-y^k\|^2+2\|y^k-x_*\|^2$，得到距离平方线性收敛因子

$$
1-\tfrac12\min(1-\theta^2,2\gamma_{\min}\mu)\in(0,1).
$$

这表明即使映射只能局部 Lipschitz，回溯在有界迭代区域内仍保留定量强单调速率。下一章研究一种不反复回溯的自适应规则：用当前观察的两点斜率调整下一轮步长，允许初始若干步不满足局部验收式，再通过累计步长变化预算证明收敛。

## 习题

<div data-mb-exercise="ch91-ex01">

证明局部 Lipschitz 映射在有限维任意闭球上 Lipschitz，详细解释有限覆盖及线段细分步骤。

</div>
<div data-mb-exercise="ch91-ex02">

取 $f=0,B(x)=x^3$、$x^0=1$、$\bar\gamma=1,\rho=1/2,\theta=1/2$。逐次核对首次验收的步长及其更新点，说明为什么该映射虽非全局 Lipschitz 仍满足本章假设。

</div>
<div data-mb-exercise="ch91-ex03">

从近端非扩张性与解固定点证明所有试探点的有界性。再证明统一步长下界 $\gamma_{\min}$，并说明为何不需在算法中知道该常数。

</div>
<div data-mb-exercise="ch91-ex04">

从核心不等式推导加权平均的复合间隙界。说明在变步长下为何自然使用 $\gamma_k$ 加权，而不是把加权和不加论证地换成简单平均。

</div>
<div data-mb-exercise="ch91-ex05">

若 $\mu=2$，$\theta=3/4$，且证明得到 $\gamma_{\min}=1/10$，计算本章保证的距离平方收敛因子及真实残差上界常数（以 $\|x^0-x_*\|/\sqrt N$ 为尺度）。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
