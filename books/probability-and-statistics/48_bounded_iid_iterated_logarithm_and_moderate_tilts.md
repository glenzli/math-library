# 第四十八章　有界的独立增量没有正态尾，怎样仍得到同一重对数常数

独立抛硬币的部分和与布朗运动不是同一个过程，在高阈值处也不能只靠中心极限定理替换尾概率。不过重对数律只需控制一种介于单步正态尺度和线性偏差之间的阈值。本章用指数型最大不等式做保持路径的上界，再把分布轻微倾斜到所需的偏差附近，用简单的二阶矩把尾概率从下方找回来。

## 48.1 有界增量的两个指数估计

设 $X_i$ 独立同分布，$EX_i=0$，$\operatorname{Var}(X_i)=\sigma^2>0$，并且 $|X_i|\le K$，$S_n=\sum_{i\le n}X_i$。令 $\psi(\lambda)=\log E e^{\lambda X_1}$。有界性给 $\psi$ 在零附近有有界的三阶导数，故

$$
 \psi(\lambda)=\sigma^2\lambda^2/2+O(|\lambda|^3),\qquad
 \psi'(\lambda)=\sigma^2\lambda+O(\lambda^2).
$$

**命题 48.1（指数最大界与中偏差对数渐近）。** 对 $\lambda>0$ 和 $x>0$，
$$
 P\left(\max_{j\le m}S_j\ge x\right)\le e^{-\lambda x+m\psi(\lambda)}.
 \tag{48.1}
$$
若 $x_m/\sqrt m\to\infty$ 且 $x_m/m\to0$，则
$$
 \log P(S_m\ge x_m)
 =-(1+o(1))\frac{x_m^2}{2m\sigma^2}.
 \tag{48.2}
$$

**证明。** $e^{\lambda S_j-j\psi(\lambda)}$ 是期望一的非负鞅，且 Jensen 给 $\psi(\lambda)\ge0$。一旦某时刻 $j\le m$ 超过 $x$，鞅就达到至少 $e^{\lambda x-m\psi(\lambda)}$；用非负鞅最大不等式即得（48.1）。在（48.1）中取 $\lambda=x_m/(m\sigma^2)$，由泰勒展开得到（48.2）的上界。

为证下界，取足够大的固定 $C>0$，选择小的 $\lambda_m>0$ 使 $m\psi'(\lambda_m)=x_m+C\sqrt m$。这个解在零附近存在，因为 $\psi''(0)=\sigma^2>0$，且右端除以 $m$ 趋零。按密度 $e^{\lambda_m S_m-m\psi(\lambda_m)}$ 改权，新的 $m$ 个增量仍独立且同分布，和的均值为 $x_m+C\sqrt m$，方差为 $m\psi''(\lambda_m)=O(m)$；选择 $C$ 使 Chebyshev 保证新区间 $[x_m,x_m+2C\sqrt m]$ 的概率至少 $1/2$。将权重换回，真实尾概率至少

$$
 \tfrac12\exp\left[-\lambda_m(x_m+2C\sqrt m)+m\psi(\lambda_m)\right].
$$

已有 $\lambda_m=(1+o(1))x_m/(m\sigma^2)$。新增 $\sqrt m$ 量级的两项比 $x_m$ 小，三阶余项相对主项也趋零；于是上式的对数恰给下侧所需的同一主项。该引理不需要在不断变化的阈值处直接套用普通中心极限定理。

## 48.2 把两套几何格子搬到整数

**定理 48.2（有界独立同分布和的重对数律）。** 若以上假定成立，则几乎必然
$$
 \limsup_{n\to\infty}\frac{S_n}{\sigma\sqrt{2n\log\log n}}=1,\qquad
 \liminf_{n\to\infty}\frac{S_n}{\sigma\sqrt{2n\log\log n}}=-1.
 \tag{48.3}
$$

**证明。** 写 $a_n=\sigma\sqrt{2n\log\log n}$。给 $\delta>0$，选 $1<q<(1+\delta)^2$，令 $n_k=\lfloor q^k\rfloor$（稍后这些整数严格递增）。在（48.1）取 $m=n_{k+1}$、$x=(1+\delta)a_{n_k}$ 与 $\lambda=x/(m\sigma^2)$，得越界概率不超过
$\exp[-((1+\delta)^2/q+o(1))\log\log n_k]$。
同样估计负侧。因为 $\log\log n_k=\log k+O(1)$、指数可在大 $k$ 时压在严格大于一的常数之上，所以概率可加。这给在所有后续整数时刻最终 $|S_n|\le(1+\delta)a_n$，对可数个 $\delta$ 取交得到上界。

下界固定 $0<\delta<1$，改取足够大的 $q$。不相交块的增量 $S_{n_k}-S_{n_{k-1}}$ 相互独立。令块长 $m_k=n_k-n_{k-1}$，阈值 $x_k=(1-\delta/2)a_{n_k}$，它满足（48.2）的两个渐近比例；于是该块超过阈值的概率为
$$
 \exp\left[-\left(\frac{(1-\delta/2)^2}{1-1/q}+o(1)\right)
          \log\log n_k\right].
$$
选 $q$ 使指数严格小于一，第二 Borel–Cantelli 保证无限多块成功。由上界，旧值最终满足 $|S_{n_{k-1}}|\le2a_{n_{k-1}}$，并且 $a_{n_{k-1}}/a_{n_k}\to q^{-1/2}$；再把 $q$ 选大到 $2q^{-1/2}<\delta/2$，就不会被旧块抵消。于是无限次有 $S_{n_k}\ge(1-\delta)a_{n_k}$。让 $\delta$ 缩小并对 $-X_i$ 应用相同论证，即得两个极限。

## 48.3 它给样本均值一条怎样的界

若原始观测 $Y_i$ 有均值 $\mu$，把 $X_i=Y_i-\mu$ 代入，则样本均值 $\overline Y_n$ 的逐路径极限尺度为 $\sigma\sqrt{2\log\log n/n}$。选得比它窄一个固定比例的对称界，会在同一条路径上被无限次越过；选得略宽则逐路径最终有效。这是长期包络，不说明一个给定有限起始时刻以来的覆盖概率。证明只处理有界独立同分布增量，是经典有限二阶矩重对数律的特殊情形；仅有有限方差时，需另外处理稀有大增量，不能把这里有界矩母函数的步骤原样套用。

## 习题

[查看本章题解](SOLUTIONS.md#第四十八章)

<div data-mb-exercise="ch48-ex01">

**练习 48.1（对称符号的矩母函数）。** 对等概率 $X_i=\pm1$，写出 $\psi$，计算其在零附近第一个非零项，并由（48.1）解释当 $x=o(m)$ 时最大和的指数主项。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2（倾斜后的偏移为何取平方根量级）。** 在（48.2）下界证明中，写出倾斜后均值和方差，说明取 $C\sqrt m$ 的偏移怎样让 Chebyshev 提供固定正概率，又为何它不会改变指数主项。

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3（标准化里的块长）。** 固定几何比 $q$，计算 $m_k/n_k$ 的极限，并由此核对下界的指数因子。解释若把 $m_k$ 错写成 $n_k$，会忽略下界所需的哪一个选择。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4（路径界不是有限时置信度）。** 对 $0<c<1$，说明样本均值何时会越过 $\mu\pm c\sigma\sqrt{2\log\log n/n}$。对 $c>1$ 给出定理所保证的结论，并说明它为何不能单独给出从预先固定 $n_0$ 起的覆盖概率。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5（标准差也要由样本估计）。** 设 $s_n^2=n^{-1}\sum_i(Y_i-\overline Y_n)^2$。在第 48.3 节的有界假设下，证明把 $\sigma$ 换成 $s_n$ 仍给同样的两个归一化极限；指出如何处理有限步可能出现的 $s_n=0$。

</div>
