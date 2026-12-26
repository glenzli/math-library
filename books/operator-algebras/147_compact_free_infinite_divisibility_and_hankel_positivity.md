# 第一百四十七章　紧支撑自由无限可分性与累积量 Hankel 判据

一个概率分布是否能拆成任意多个同分布的自由独立变量之和，是自由概率中的无限可分性问题。上一章的 Fock 模型表明，只要高阶累积量能够表达为一个自伴算子的向量矩，就可以通过缩小向量长度产生任意分数强度。反向，如果分布具有任意阶自由卷积根，那么这些根的低强度展开会迫使累积量矩阵满足非负性。本章证明这两条观察在紧支撑范围内构成精确的等价判据，并进一步给出 R 变换的积分表示。全章只讨论紧支撑分布及其紧支撑卷积根，不把这一论证未经修改地用于任意无界概率分布。

## 147.1　定义与必要性

对紧支撑实概率测度 $\mu$，称其在紧支撑类内自由无限可分，若每个正整数 $N$ 都存在紧支撑实概率测度 $\mu_N$，满足
$$
\mu=\underbrace{\mu_N\boxplus\cdots\boxplus\mu_N}_{N\text{ 项}}.
$$
记 $\mu$ 的自由累积量为 $\kappa_k$。因矩为实数，递归公式保证累积量也为实数。由自由加法定理，任何上述根的累积量必为 $\kappa_k/N$，所以在紧支撑类内一旦存在就唯一。

称累积量序列条件 Hankel 正定，若对任意 $m\ge1$ 和 $c_1,\ldots,c_m\in\mathbb C$，
$$
\sum_{i,j=1}^m\overline{c_i}c_j\kappa_{i+j}\ge0.
\tag{147.1}
$$

**命题 147.1（无限可分的必要条件）。** 若 $\mu$ 在紧支撑类内自由无限可分，则 (147.1) 成立。

**证明。** 每个 $\mu_N$ 的第 $\ell$ 阶矩由自由累积量 $N^{-1}\kappa_k$ 给出
$$
m_\ell(\mu_N)=\frac{\kappa_\ell}{N}
+\sum_{\substack{\pi\in NC(\ell)\\|\pi|\ge2}}
N^{-|\pi|}\prod_{B\in\pi}\kappa_{|B|}.
$$
固定阶数 $\ell$，乘以 $N$ 后让 $N\to\infty$，便有 $N m_\ell(\mu_N)\to\kappa_\ell$。令 $p(t)=\sum_{i=1}^m c_it^i$（无常数项），因 $\mu_N$ 为正概率测度，
$$
N\int |p(t)|^2\,d\mu_N(t)=
\sum_{i,j=1}^m\overline{c_i}c_j N m_{i+j}(\mu_N)\ge0.
$$
有限求和逐项取极限，得到 (147.1)。证毕。

例如取矩阵的指标 $i,j=1,2$，必要条件为
$$
\kappa_2\ge0,\quad\kappa_4\ge0,\quad
\kappa_2\kappa_4-\kappa_3^2\ge0.
$$
中心化随机符号的累积量 $\kappa_4=-1$，因此它不能属于这一无限可分类。

## 147.2　从条件正定到有界自伴算子

第 143 章已经证明紧支撑概率测度的 R 变换在原点附近解析。因此由某个充分小圆周上的 Cauchy 系数估计，存在 $C>0,R\ge1$ 使
$$
|\kappa_{n+2}|\le CR^n\qquad(n\ge0).
\tag{147.2}
$$
这里可先取半径 $0<r<1$ 的解析闭圆盘，由系数估计 $|\kappa_{n+2}|\le M_r r^{-n-1}$，再令 $R=1/r,C\ge M_r/r$。

**引理 147.2（有界矩的 Hilbert 空间实现）。** 设实数序列 $(s_n)_{n\ge0}$ 满足
$$
\sum_{i,j=0}^m\overline{a_i}a_j s_{i+j}\ge0
\quad(m\ge0),\qquad |s_n|\le CR^n\quad(R\ge1).
$$
则存在复 Hilbert 空间 $K$、向量 $f\in K$ 及有界自伴算子 $T$，使 $\|T\|\le R$ 且
$$
s_n=\langle f,T^n f\rangle\quad(n\ge0).
\tag{147.3}
$$

**证明。** 令 $L:\mathbb C[t]\to\mathbb C$ 是满足 $L(t^n)=s_n$ 的线性泛函，定义半内积 $\langle p,q\rangle=L(\overline p q)$，其中 $\overline p$ 表示系数共轭，形式变量 $t$ 保持不变。Hankel 条件保证 $\langle p,p\rangle\ge0$，故有 Cauchy–Schwarz 不等式。对任意多项式 $p=\sum a_it^i$，令
$$
b_n=L(t^{2n}|p|^2)=\langle t^np,t^np\rangle\ge0.
$$
由 Cauchy–Schwarz，
$$
b_{n+1}^2=|\langle t^np,t^{n+2}p\rangle|^2\le b_n b_{n+2}.
\tag{147.4}
$$
同时增长界给
$$
b_n\le C R^{2n}\left(\sum_i|a_i|R^i\right)^2.
\tag{147.5}
$$
若 $b_0=0$，(147.4) 给 $b_1=0$。若 $b_0>0$ 且 $b_1=0$，自然 $b_1\le R^2b_0$。剩下 $b_0,b_1>0$ 的情形，(147.4) 归纳保证所有 $b_n>0$，且比值 $b_{n+1}/b_n$ 非递减。因此 $b_n\ge b_0(b_1/b_0)^n$；与 (147.5) 比较后取 $n$ 次根并让 $n\to\infty$，得到 $b_1/b_0\le R^2$。各情形统一为
$$
\langle tp,tp\rangle\le R^2\langle p,p\rangle.
$$

由此，零模多项式空间 $\mathcal N=\{p:\langle p,p\rangle=0\}$ 在乘 $t$ 下保持不变。对 $\mathbb C[t]/\mathcal N$ 取 Hilbert 完备化 $K$，乘 $t$ 的映射良定义且范数不超过 $R$，延拓为有界算子 $T$。因为 $t$ 实形式变量，$\langle tp,q\rangle=\langle p,tq\rangle$，所以延拓到整个 Hilbert 空间的 $T$ 自伴。取 $f=[1]$，则 $\langle f,T^nf\rangle=L(t^n)=s_n$，得到 (147.3)。若 $\mathcal N$ 为全空间，$K=\{0\}$，上述等式仍有效。证毕。

增长假设的作用，不只是保证形式矩序列有限，而是确保乘 $t$ 在 Hilbert 半范数下全局有界，因而无需额外选择无界对称算子的自伴扩张。

## 147.3　紧支撑的充要判据

**定理 147.3（Hankel 判据）。** 对紧支撑实概率测度 $\mu$，以下两条等价：

1. $\mu$ 在紧支撑类内自由无限可分。
2. 它的自由累积量满足 (147.1)。

**证明。** 必要性已由命题 147.1 证明。

反之，令 $s_n=\kappa_{n+2}$。条件 (147.1) 就是引理 147.2 的 Hankel 非负条件：将其指标同时减去一即可。增长界 (147.2) 也满足引理，因此构造 $K,f,T$，使 $\kappa_k=\langle f,T^{k-2}f\rangle$ 对 $k\ge2$ 成立。

固定任意 $u\ge0$，在这一 Fock 空间构造
$$
X_u=X(u\kappa_1,\sqrt u\,f,T).
$$
由定理 146.3，$\kappa_1(X_u)=u\kappa_1$，对于 $k\ge2$，
$$
\kappa_k(X_u)=\langle\sqrt u f,T^{k-2}\sqrt u f\rangle
=u\kappa_k.
$$
其分布 $\mu_u$ 为紧支撑实概率测度。取 $u=1/N$，$N$ 个自由卷积根的 R 芽之和正是原测度的 R 芽；由唯一性 $\mu_{1/N}^{\boxplus N}=\mu$。于是 $\mu$ 自由无限可分。$u=0$ 时虽保持算子仍在 Fock 其他层上作用，真空不受作用，R 芽为零，故 $\mu_0=\delta_0$。证毕。

**推论 147.4（卷积半群）。** 上述条件成立时存在唯一的紧支撑测度族 $(\mu_u)_{u\ge0}$ 满足 $R_{\mu_u}=uR_\mu$，且 $\mu_0=\delta_0,\mu_1=\mu,\mu_u\boxplus\mu_v=\mu_{u+v}$。此外 $u\mapsto\mu_u$ 弱连续。

**证明。** 存在性由定理 147.3 的模型构造，唯一性及卷积半群关系来自 R 芽相加。对于 $u$ 在任一紧区间 $[0,U]$ 上，Fock 模型范数统一不超过 $U|\kappa_1|+2\sqrt U\,\|f\|+\|T\|$。每阶矩为有限个 $u\kappa_k$ 的乘积和，因此关于 $u$ 连续。对任意有界连续测试函数，在该共同紧支撑上以多项式一致逼近，积分连续性从多项式推广到该函数。故测度族弱连续。证毕。

## 147.4　紧支撑自由无限可分分布的积分表示

**定理 147.5（R 变换的正测度表示）。** 紧支撑的自由无限可分分布存在唯一的实数 $c$ 和唯一紧支撑有限正测度 $\rho$，使
$$
R_\mu(w)=c+w\int\frac{1}{1-tw}\,d\rho(t).
\tag{147.6}
$$
反过来，对任意实数 $c$ 与紧支撑有限正测度 $\rho$，上式给出的解析芽对应一个唯一紧支撑自由无限可分分布。

**证明。** 在必要方向，通过引理 147.2 的 $T,f$ 取 $T$ 的谱测度 $E_T$，令 $\rho(B)=\langle f,E_T(B)f\rangle$。这是有限正 Borel 测度，总质量 $\|f\|^2=\kappa_2$，支撑在 $[-\|T\|,\|T\|]$。连续泛函演算/谱积分给 $\int t^n\,d\rho(t)=\langle f,T^n f\rangle=\kappa_{n+2}$。取 $c=\kappa_1$，将 R 级数求和得 (147.6)。唯一性方面，R 芽决定 $c$ 以及 $\rho$ 全部矩（包括总质量），双方有限正测度若支撑在共同紧区间，由多项式逼近相等。

反向，取 $K=L^2(\rho)$、$f=1$、$T$ 为坐标乘法。若 $\rho=0$，定义 $f=0$ 于零空间。坐标有界自伴，定理 146.3 的模型给 R 芽恰为 (147.6) 的紧支撑概率测度。其二阶及更高累积量为 $\rho$ 的各阶矩，保证 (147.1)：相应二次型为 $\int|\sum_{i=1}^m c_i t^{i-1}|^2\,d\rho(t)\ge0$。由定理 147.3 它无限可分，唯一性仍由 R 芽取得。证毕。

半圆分布 $\sigma_{c,v}$ 的表示测度为 $v\delta_0$。上一章的复合自由 Poisson 对应 $\rho(dt)=t^2\,d\nu(t)$ 及 $c=\int t\,d\nu(t)$。两者不同来源的贡献都被 (147.6) 的有限正测度统一表示。这里的 $\rho$ 不是要求概率归一的自由卷积因子，而是记录从二阶开始的累积量矩序列的参数。

## 习题

[查看本章题解](SOLUTIONS.md#第一百四十七章)

<div data-mb-exercise="ch147-ex01">

**练习 147.1（低阶必要判据）。** 设紧支撑自由无限可分分布方差 $v>0$，中心化三、四阶矩分别为 $m_3,m_4$。证明 $m_4\ge2v^2+m_3^2/v$。

</div>

<div data-mb-exercise="ch147-ex02">

**练习 147.2（零方差）。** 若某个条件 Hankel 正定的累积量序列满足 $\kappa_2=0$，证明其所有 $\kappa_k$（$k\ge2$）为零，并识别对应的紧支撑分布。

</div>

<div data-mb-exercise="ch147-ex03">

**练习 147.3（指数矩界不可忽略）。** 取标准正态测度的矩 $s_n$，证明其 Hankel 矩阵非负但不存在固定 $C,R$ 使 $|s_n|\le CR^n$，因此引理 147.2 的有界表示结论不能只依靠 Hankel 非负。

</div>

<div data-mb-exercise="ch147-ex04">

**练习 147.4（半群的参数）。** 设 (147.6) 中 $c=3$、$\rho=2\delta_0+4\delta_2$。求 $\mu_u$ 的 R 变换、均值、方差及第三阶累积量，并识别为点质量、半圆、自由 Poisson 的自由和。

</div>

<div data-mb-exercise="ch147-ex05">

**练习 147.5（只有一个非零点的表示测度）。** 若 $\mu$ 在紧支撑类内自由无限可分，且 $\kappa_2>0$、$\kappa_2\kappa_4=\kappa_3^2$，证明表示测度必集中在一个点，并分别讨论此点为零及非零时的分布形式。

</div>
