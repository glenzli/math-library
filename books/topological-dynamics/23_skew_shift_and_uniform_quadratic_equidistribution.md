# 第二十三章　环面上每一步都加上当前位置，为什么仍能均匀遍历

圆周上的无理旋转每一步只加同一个数，因此一条轨道可以用等比和检验。把它放进环面，并令第二坐标每次加上第一坐标的当前位置，第二坐标就累积出二次项：初始位置改变的不只是相位，还改变一次系数。本章先对二次相位做差分，再把对初始位置完全一致的估计变成极小性和唯一遍历。

## 23.1　斜移的二次轨道

写 $\mathbb T=\mathbb R/\mathbb Z$，$e(t)=e^{2\pi i t}$。取固定的非零整数 $d$ 与无理数 $\alpha$，定义
$$
S(x,y)=(x+\alpha,\ y+d x)\pmod1.
$$
$d$ 为整数保证按模一取第一坐标时，第二坐标的结果也不依赖代表元。$S$ 是同胚，逆映射先恢复 $x=x'-\alpha$，再取 $y=y'-d(x'-\alpha)$。归一化 Haar 测度记为 $m_2$；对第二坐标再对第一坐标积分，圆周平移保持积分，故 $S$ 保持 $m_2$。逐次代入给
$$
S^n(x,y)=\left(x+n\alpha,\ y+d n x+d\binom n2\alpha\right),\qquad n\ge0 .
\tag{23.1}
$$
证明只需用 $\binom{n+1}2-\binom n2=n$ 作一次归纳。对 Fourier 特征函数 $e(kx+\ell y)$，沿轨道的相位为
$$
kx+\ell y+n(k\alpha+\ell d x)+\ell d\alpha\binom n2 .
\tag{23.2}
$$
当 $\ell=0$ 时是普通旋转；当 $\ell\ne0$ 时，需要一个能控制任意一次系数的二次和估计。

## 23.2　把一段长和转成相邻段的乘积

**引理 23.1（有限 van der Corput 差分估计）。** 若 $|u_j|\le1$ 对 $0\le j<N$，且 $1\le H\le N$，则
$$
\left|\frac1N\sum_{j=0}^{N-1}u_j\right|^2
\le \frac{N+H-1}{NH}
\left(1+2\sum_{h=1}^{H-1}\Bigl(1-\frac hH\Bigr)
 \left|\frac1N\sum_{j=0}^{N-1-h}u_{j+h}\overline{u_j}\right|\right).
\tag{23.3}
$$

**证明。** 在原区间外令 $u_j=0$。每个 $u_j$ 在双和 $\sum_t\sum_{a=0}^{H-1}u_{t-a}$ 中出现 $H$ 遍，且有贡献的 $t$ 最多 $N+H-1$ 个。对外层和用 Cauchy–Schwarz，得双和绝对值的平方不超过 $(N+H-1)\sum_t|\sum_a u_{t-a}|^2$。展开内层平方，同指标的项给 $H\sum_j|u_j|^2\le HN$；相差 $h$ 的指标对有 $H-h$ 个，往返两种方向共给不超过 $2(H-h)|\sum_j u_{j+h}\overline{u_j}|$。除以 $N^2H^2$ 即得。$\square$

对式 (23.2) 取复指数。差分相位在步长 $h$ 下为一次式，其每次递增量为 $\ell d h\alpha$，与初始坐标无关。若 $\ell\ne0$，每个固定 $h\ge1$ 的内和用等比和至多为
$$
\left|\sum_{j=0}^{N-1-h} u_{j+h}\overline{u_j}\right|
\le\frac{2}{|1-e(\ell d h\alpha)|}.
$$
分母非零由 $\ell d h$ 是非零整数和 $\alpha$ 无理保证。对固定 $H$ 令 $N\to\infty$，式 (23.3) 的右边在初始点一致的上极限不超过 $1/H$。再令 $H\to\infty$ 得平均趋零。这个顺序没有要求所有 $h$ 的分母统一远离零。

## 23.3　从统一平均识别整个动力系统

**定理 23.2（斜移的严格遍历）。** 对每个 $f\in C(\mathbb T^2)$，
$$
\sup_{(x,y)\in\mathbb T^2}
\left|\frac1N\sum_{n=0}^{N-1} f(S^n(x,y))-\int_{\mathbb T^2} f\,\mathrm dm_2\right|
\longrightarrow0 .
$$
因此 $m_2$ 是唯一不变概率，每条正向轨道都稠密。

**证明。** 对 $(k,\ell)\ne(0,0)$，若 $\ell=0$，$k\ne0$ 且 $e(k\alpha)\ne1$，直接等比求和得一致趋零；若 $\ell\ne0$，用上节。常数函数的平均恒等于常数。由线性，这对所有三角多项式成立。三角多项式共轭封闭并分离环面上的点，按 Stone–Weierstrass 定理在连续函数的一致范数下稠密。将轨道平均与空间积分各在同一逼近下估计一次，便得统一结论。

若 $\nu$ 是不变概率，轨道平均对 $\nu$ 的积分恒为 $\int f\,\mathrm d\nu$，其统一极限却为 $\int f\,\mathrm dm_2$。所有连续函数的积分相同推出 $\nu=m_2$。若 $O$ 是任一非空开集，取支撑在 $O$ 内、在某个小邻域正的连续非负函数；其 Haar 积分正，所以任何起点的轨道平均最终为正。于是每条正向轨道都进入 $O$，事实上去掉任意有限初段后仍会进入。$\square$

极小性和唯一遍历并存称为**严格遍历**。这个例子不是两个圆周旋转的直积：第二坐标的增量依赖第一坐标。一圈轨道仍近似 Haar 测度，并不表示相隔很久的观察相互无关；下一章会精确分开这两个问题。更一般斜积的经典背景见 [Hillel Furstenberg, Strict ergodicity and transformation of the torus](https://cris.huji.ac.il/en/publications/strict-ergodicity-and-transformation-of-the-torus/)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 写出 $S^{-1}$，并证明式 (23.1) 在负整数 $n$ 也成立，此时约定 $\binom n2=n(n-1)/2$。直接核对 $n=-1$ 与逆映射一致。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 若 $\alpha=a/b$ 为既约有理数，构造一个不同于 $m_2$ 的不变概率。指出哪个非平凡 Fourier 特征函数的轨道平均不趋零。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 当 $k\ne0$ 固定时，给出 $e(kx)$ 的轨道平均绝对值的有限 $N$ 上界。解释为什么这个估计虽对初始点统一，却不能据此得到对所有无理 $\alpha$ 一致的趋零结论；用 $k=1$ 给出一个反例列。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 令 $S_\beta(x,y)=(x+\alpha,y+d x+\beta)$。找一个常数水平方向平移，将它共轭到 $S$。由此说明它是否严格遍历，并给出不变概率。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 令 $\xi$ 固定无理。对任意 $f\in C(\mathbb T)$，证明序列 $\xi n^2+\beta n+\gamma\bmod1$ 的前 $N$ 项平均趋于 Haar 积分，且对 $\beta,\gamma$ 一致。先证明非零 Fourier 频率的情形。

</div>
