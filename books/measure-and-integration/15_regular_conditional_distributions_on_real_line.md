# 第十五章　实值随机变量的正则条件分布

对具有连续分布的观测变量，固定观测值的概率可以为零，因而不能直接以联合概率与该概率之比定义条件律。单个事件的条件期望仅在几乎处处意义下确定，不能直接将任意选取的各事件条件概率组成概率测度。对实值随机变量，可先在有理阈值组成的可数族上选取相容版本，再经右连续分布函数构造正则条件分布。

## 15.1 正则条件分布与概率核

设 $(\Omega,\mathcal F,\mathbb P)$ 是概率空间，$X:\Omega\to\mathbb R$ 为实值可测变量，$Y:\Omega\to(S,\mathcal S)$ 可测，记 $\lambda=\mathbb P\circ Y^{-1}$。本章不要求 $S$ 有拓扑，也不要求 $\lambda$ 有密度。

**定义 15.1（正则条件分布）。** 函数 $\kappa:S\times\mathcal B(\mathbb R)\to[0,1]$ 称为 $X$ 给定 $Y$ 的正则条件分布，如果对每个 $y$，$\kappa(y,\cdot)$ 是概率测度；对每个 Borel 集 $A$，$\kappa(\cdot,A)$ 是可测函数；并且
$$
\mathbb P(X\in A,Y\in B)=\int_B\kappa(y,A)\,\lambda(dy)\quad(B\in\mathcal S). \tag{15.1}
$$
前两条性质合起来称 $\kappa$ 为概率核。第三条不要求能够单独从两个都为零的概率求 $\kappa(y,A)$。若 $\{y\}\in\mathcal S$ 且 $\lambda(\{y\})>0$，那么在（15.1）取 $B=\{y\}$ 即可得到相应的概率比值公式。

## 15.2 正则条件分布的存在与唯一性

**定理 15.2（存在性与同一零集外的唯一性）。** 上述实值 $X$ 与一般可测 $Y$ 总有正则条件分布。若 $\kappa,\widetilde\kappa$ 都满足定义，则存在同一个 $\lambda$-零集 $N$，使对 $y\notin N$，两者作为 $\mathbb R$ 上的概率测度相同。

**证明。** 对每个有理数 $r$，定义 $\nu_r(B)=\mathbb P(X\le r,Y\in B)$。有 $0\le\nu_r\le\lambda$，因此第十章的 Radon–Nikodym 定理给出可测版本 $g_r=d\nu_r/d\lambda$，可取在 $[0,1]$ 中。若 $r<s$，则 $\nu_r\le\nu_s$，故 $g_r\le g_s$ 几乎处处。所有有理数对可数，可取这些不等式共同成立的满测度集。在此共同满测度集上，$g_n\uparrow1,\ g_{-n}\downarrow0$ 也几乎处处成立：取单调极限，其积分分别是 $\lim_n\mathbb P(X\le n)=1$ 和 $\lim_n\mathbb P(X\le-n)=0$，上下界迫使极限为所写常数。对每个有理 $r$，用有理序列 $r+1/n\downarrow r$ 得 $g_{r+1/n}\downarrow g_r$ 几乎处处：极限不小于 $g_r$，而积分都趋于 $\mathbb P(X\le r)$，所以差为零。再取一次可数并集去掉这一批例外，得到满测度集 $S_0$。

在 $S_0$ 中定义
$$
F_y(x)=\inf\{g_r(y):r\in\mathbb Q,\ r>x\}. \tag{15.2}
$$
它不减，尾极限为 $0,1$，且 $F_y(r)=g_r(y)$ 对有理 $r$ 成立。若 $x_n\downarrow x$，任取有理 $r>x$，最终 $x_n<r$，故 $F_y(x_n)\le g_r(y)$；取下确界并结合单调性得到右连续。按[第十七章定理 17.1](17_stieltjes_measures_and_bounded_variation.md)证明的实线分布函数与概率律的对应，$F_y$ 唯一确定概率 $\kappa(y,\cdot)$；在 $S\setminus S_0$ 选取任意一个固定概率测度，例如 $\delta_0$。

对有理半线 $A=(-\infty,r]$，函数 $\kappa(\cdot,A)$ 可测，且（15.1）由构造成立。具有可测性的集合族包含全空间，并对补集与可数不交并封闭；由 $\pi$-$\lambda$ 定理，它包含 Borel 集。再对固定 $B$ 用相同论证延拓（15.1），即得存在。若两核都满足（15.1），在每个有理半线上它们是同一个导数的两个版本；把可数个例外集并起来，在其外两测度在全部有理半线上相等，故相同。这里不能改用不可数多的逐事件版本而不控制其例外集。

## 15.3 联合密度与条件积分公式

**命题 15.3（由密度或条件核作积分）。** 若 $(X,Y)\in\mathbb R^2$ 有联合密度，取它的非负 Borel 可测版本 $f(x,y)$（可直接用 Borel 长度测度及 Radon–Nikodym 定理），令 $f_Y(y)=\int f(x,y)\,dx$。在 $0<f_Y(y)<\infty$ 上可取
$$
\kappa(y,A)=\frac{\int_A f(x,y)\,dx}{f_Y(y)} .
$$
在其余观测值处取同一个固定概率测度。更一般地，若 $g:\mathbb R\to\mathbb R$ 是 Borel 可测函数且 $g(X)$ 可积，则 $y\mapsto\int g(x)\kappa(y,dx)$ 在 $\lambda$ 几乎处处有限（在不可积的截面上补零），其与 $Y$ 复合给出 $\mathbb E[g(X)\mid\sigma(Y)]$ 的版本。

**证明。** 对密度公式，用 Tonelli 作 $x$ 积分；$f_Y$ 是 $\lambda$ 的密度，将密度公式乘以 $f_Y$ 后在 $B$ 上积分，正好给（15.1）。证明一般的条件期望式，从 $g=\mathbf1_A$ 的（15.1）开始，经过有限线性组合与非负函数的单调逼近，再取可积函数的正负部。对 $|g|$ 同一论证给出外层积分有限，所以无穷大只可能出现于 $\lambda$-零集；在那里重设为零，不影响条件期望版本。

### 延伸阅读

[Pitman 的条件期望讲义](https://www.stat.berkeley.edu/users/pitman/s205f02/lecture15.pdf#page=5) 阐述正则条件分布。本章给出的构造依赖实线的可数阈值，未断言任意值域上的概率核都能用同一证明获得。

## 习题

<div data-mb-exercise="ch15-ex01">

**15.1** 取 $X$ 在 $(0,1)$ 均匀，$Y=\mathbf1_{\{X\le1/3\}}$。求两个条件分布和两个条件均值，并用全概率加权核对 $\mathbb E X$。

</div>

<div data-mb-exercise="ch15-ex02">

**15.2** 设 $X=Y$ 且 $Y$ 为 $(0,1)$ 上均匀变量。用（15.1）验证 $\kappa(y,\cdot)=\delta_y$，解释条件核与观测点概率为零的关系。

</div>

<div data-mb-exercise="ch15-ex03">

**15.3** 取 $(X,Y)$ 的联合密度 $2\mathbf1_{\{0<x<y<1\}}$。求 $Y$ 的密度、$X$ 给定 $Y=y$ 的条件密度，以及条件均值和方差。

</div>

<div data-mb-exercise="ch15-ex04">

**15.4** 在 15.2 的核上只把 $y=1/2$ 时的值改成 $\delta_{100}$。验证所得函数仍为概率核且满足（15.1），解释与唯一性定理的关系。

</div>

<div data-mb-exercise="ch15-ex05">

**15.5** 证明 $X$ 与 $Y$ 独立，当且仅当其中一个正则条件分布可以取成与 $y$ 无关的同一概率律。再说明任意另一个正则版本与这份常值核的关系。

</div>
