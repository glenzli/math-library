# 第三章　多项式里的次数怎样变成粒子数

在线性观测构成的子空间里，欧氏时间以每个模态自己的频率衰减。平方观测还包含真空分量，先减去其期望，才会留下随两倍频率衰减的部分。要在任意次数上做同样的区分，可以选一组与高斯分布正交的多项式。算出这组多项式的时间演化和乘法规则后，粒子数、产生算子与湮灭算子都会从同一张对应表里出现。

## 3.1　高斯多项式的正交分级

沿用[前两章](02_reconstruction_and_euclidean_time_translations.md)的 $d$ 个正频率 $\omega_j$。在 $\Omega$ 的实正交本征基中，零时间坐标 $q_j$ 的方差为 $c_j=(2\omega_j)^{-1}$，且各坐标独立。令 $x_j=q_j/\sqrt{c_j}$，则 $x_j$ 是相互独立的标准实正态坐标。

定义概率型 Hermite 多项式 $\mathrm{He}_r$（$r\in\mathbb N_0=\{0,1,2,\dots\}$）为下式中 $u$ 的系数，

$$
e^{ux-u^2/2}=\sum_{r=0}^{\infty}\mathrm{He}_r(x)\frac{u^r}{r!}.
\tag{3.1}
$$

每个 $\mathrm{He}_r$ 的首项为 $x^r$，因为展开 $e^{ux}e^{-u^2/2}$ 时，最高次幂只来自前一个因子。以 $X$ 为一维标准正态，由矩母函数可得

$$
\mathbb E[e^{uX-u^2/2}e^{vX-v^2/2}]=e^{uv}.
$$

在 $u=v=0$ 比较各阶导数，得到 $\mathbb E[\mathrm{He}_r(X)\mathrm{He}_k(X)]=\delta_{rk}\,r!$。这里允许把有限阶导数移入积分，因为当 $u,v$ 在零的一个固定小邻域中，导数的绝对值由一个多项式乘 $e^{b|X|}$ 控制，其中 $b<\infty$，对标准高斯可积。

对占据数向量 $\mathbf n=(n_1,\ldots,n_d)\in\mathbb N_0^d$，定义

$$
h_{\mathbf n}(q)=\prod_{j=1}^d\frac{\mathrm{He}_{n_j}(x_j)}{\sqrt{n_j!}} .
\tag{3.2}
$$

独立性给出这些向量在 $\mathcal H_{\mathrm{ref}}$ 中互相正交且范数为 $1$。由于每个 $\mathrm{He}_r$ 的首项为 $x^r$，它们的乘积张成全部多项式，故 (3.2) 是多项式闭包的一组标准正交基。

## 3.2　占据数基与时间算子

定义 $d$ 模态的**玻色 Fock 空间**为 $\mathcal F=\ell^2(\mathbb N_0^d)$，标准基为 $|\mathbf n\rangle$。这是对称张量 Fock 空间的占据数表示。具体地，给定 $N=\sum_j n_j$，在 $(\mathbb C^d)^{\otimes N}$ 中取由 $n_j$ 个第 $j$ 个标准基向量构成的简单张量，将所有互异的排列相加，再除以排列数的平方根 $\sqrt{N!/\prod_j n_j!}$。不同占据数的排列集合不相交，每一组中的张量互相正交，所得和向量单位化，且这些向量张成对称子空间。$N=0$ 的空间为 $\mathbb C$，单位向量记作 $|\mathbf 0\rangle$。

在 $\mathcal F$ 上定义对角能量算子 $H$。写 $\varepsilon_{\mathbf n}=\sum_j\omega_j n_j$，对

$$
D(H)=\left\{\psi\in\mathcal F\,\middle|\,
  \sum_{\mathbf n} \varepsilon_{\mathbf n}^2|\psi_{\mathbf n}|^2<\infty
\right\}
$$

令 $(H\psi)_{\mathbf n}=\varepsilon_{\mathbf n}\psi_{\mathbf n}$。这是非负自伴算子。对称性及非负性直接来自实非负的对角系数；若 $\psi$ 属于伴随域，用各标准基向量测试可见，伴随作用只能给出系数 $\varepsilon_{\mathbf n}\psi_{\mathbf n}$。这些系数平方可和正是原定义域条件，故两域相等。这样的能量约定令真空能量为零。

**定理 3.1（有限模态的 Fock 等价）。** 令 $\mathcal U:\mathcal F\to\mathcal H_{\mathrm{ref}}$ 把 $|\mathbf n\rangle$ 送到 $h_{\mathbf n}$。这是酉映射，它送真空到 $1$，并且

$$
\mathcal U^{-1}P_s\mathcal U=e^{-sH}\qquad(s\ge0).
\tag{3.3}
$$

其中 $e^{-sH}$ 是对角条目 $e^{-s\varepsilon_{\mathbf n}}$ 的有界算子。

**证明。** 左右两边用来定义 $\mathcal U$ 的向量系都是标准正交基，故 $\mathcal U$ 酉。由 (2.4)，标准化坐标 $x_j$ 在时间 $s$ 后的条件分布为

$$
\lambda_j x_j+\sqrt{1-\lambda_j^2}\,Y_j,\qquad
\lambda_j=e^{-s\omega_j},\quad Y_j\sim N(0,1).
$$

这里各 $Y_j$ 独立。给定 $x_j$ 对一维生成函数取期望，得

$$
\mathbb E_{Y_j}
  \big[e^{u(\lambda_j x_j+\sqrt{1-\lambda_j^2}\,Y_j)-u^2/2}\big]
=e^{(\lambda_j u)x_j-(\lambda_j u)^2/2}.
$$

比较 $u$ 的各阶导数可见 $\mathrm{He}_r(x_j)$ 是该条件平均算子的本征向量，本征值 $\lambda_j^r$。每个次数的导数交换可用与 (3.1) 相同的高斯可积控制。将各模态相乘，得到 $P_s h_{\mathbf n}=e^{-s\varepsilon_{\mathbf n}}h_{\mathbf n}$。由于算子有界，等式在标准正交基上成立就可延拓到整个 Hilbert 空间。$\square$

## 3.3　乘以场坐标为什么有两种粒子数变化

令 $\mathcal D$ 是 $\mathcal F$ 中有限线性组合的占据数基向量空间。以下的场、产生与湮灭算子以及它们的积均先在这个稠密不变域上定义。记 $\mathbf e_j$ 为第 $j$ 个坐标方向，定义

$$
a_j^\dagger|\mathbf n\rangle
=\sqrt{n_j+1}|\mathbf n+\mathbf e_j\rangle,\qquad
a_j|\mathbf n\rangle
=\begin{cases}\sqrt{n_j}|\mathbf n-\mathbf e_j\rangle,& n_j>0,\\
0,& n_j=0.\end{cases}
$$

它们在 $\mathcal D$ 上互为内积意义下的伴随。对同一模态，$a_j a_j^\dagger$ 和 $a_j^\dagger a_j$ 在 $|\mathbf n\rangle$ 上分别乘 $n_j+1$ 和 $n_j$。不同模态的操作改变不同坐标，交换顺序不改变系数或结果。由此得 $[a_j,a_k^\dagger]=\delta_{jk}I$，且所有产生算子彼此对易，所有湮灭算子彼此对易，其中 $[B,D]=BD-DB$。能量 $H$ 在 $\mathcal D$ 上也可写为 $\sum_j\omega_j a_j^\dagger a_j$。

对实测试向量 $f\in\mathbb R^d$，定义零时间场算子

$$
\widehat\phi(f)=\sum_j \sqrt{c_j}f_j(a_j^\dagger+a_j).
\tag{3.4}
$$

这个算子在 $\mathcal D$ 上对称。对 (3.1) 关于 $u$ 求导并比较系数，有

$$
x\,\mathrm{He}_r(x)=\mathrm{He}_{r+1}(x)+r\,\mathrm{He}_{r-1}(x),
$$

其中 $r=0$ 时第二项取零。因此乘以 $x_j$ 在标准正交基上表现为 $a_j^\dagger+a_j$，在 $\mathcal U$ 下，(3.4) 对应多项式坐标上的乘法 $p(q)\mapsto (f^{\mathsf T}q)p(q)$。它也正好对应时间零观测的作用，因为 $J(\phi_0(f)F)= (f^{\mathsf T}q) JF$。

例如取一个频率为 $2$ 的模态，则 $c=1/4$ 且 $\widehat\phi=\tfrac12(a^\dagger+a)$。一次作用在真空上产生 $\tfrac12|1\rangle$，再作用一次得到

$$
\widehat\phi^{\,2}|\mathbf0\rangle
=\tfrac14|\mathbf0\rangle+\tfrac{\sqrt2}{4}|2\rangle .
$$

正规序把乘积展开成产生与湮灭算子的单项式，保留各项的系数，并把每项中的产生算子全部排到左边。计算原算子乘积与正规序之差时，再用对易关系处理交换产生的项。对两个实测试向量，在 $\mathcal D$ 上

$$
:\widehat\phi(f)\widehat\phi(g):
=\widehat\phi(f)\widehat\phi(g)-f^{\mathsf T}C_0 g\, I.
\tag{3.5}
$$

实际重排时，只有 $a_j a_k^\dagger$ 会贡献额外项 $\delta_{jk}I$，相乘的权重之和为 $\sum_j c_j f_j g_j$。在这个单模态例中，$:\widehat\phi^2:|\mathbf0\rangle$ 只保留两粒子部分，且

$$
\langle \mathbf0|:\widehat\phi^2:\,e^{-sH}:\widehat\phi^2:|\mathbf0\rangle
=\tfrac18 e^{-4s}.
$$

即使只保留一个模态，$|0\rangle,|1\rangle,|2\rangle,\ldots$ 也都是 $\mathcal F$ 的占据数基向量。如果用一对有限维矩阵 $B,D$ 试图满足 $[B,D]=I$，迹的循环性给出 $\operatorname{tr}([B,D])=0$，而在任何非零维数都 $\operatorname{tr}(I)>0$。有限模态的等价保留了全部占据数。

## 3.4　重新得到原来的有序欧氏相关函数

**命题 3.2（所有有限有序时刻的匹配）。** 对任意 $k\ge1$、$t_1\le\cdots\le t_k$ 和实测试向量 $f_i\in\mathbb R^d$，定义 $\Delta_i=t_{i+1}-t_i\ge0$，则

$$
\mathbb E\!\left[\prod_{i=1}^{k}\phi_{t_i}(f_i)\right]
=\langle \mathbf0|\widehat\phi(f_1)e^{-\Delta_1 H}
  \widehat\phi(f_2)\cdots e^{-\Delta_{k-1}H}
  \widehat\phi(f_k)|\mathbf0\rangle .
\tag{3.6}
$$

$k=1$ 时右侧无时间算子。

**证明。** 由平稳性将所有时间减去 $t_1$。令 $M_f$ 表示在多项式上乘以 $f^{\mathsf T}q$。用 (2.3) 的 Markov 性，最右的因子在给定较早的时刻后，条件平均可写成在 $t_{k-1}$ 对应坐标上求值的 $P_{\Delta_{k-1}}M_{f_k}1$。将该值乘以前一个线性因子，再向前一时刻做条件平均。如此反复直到 $t_1$，得到左侧为

$$
\langle 1, M_{f_1} P_{\Delta_1} M_{f_2}\cdots
P_{\Delta_{k-1}} M_{f_k}1\rangle_{L^2(\nu)}.
$$

若相邻时刻相同，$P_0=I$，该步直接相乘。每一步都在多项式上，故可用 (3.3) 与 (3.4) 把式子变换到 Fock 的 $\mathcal D$ 上，得到 (3.6)。$\square$

例如 $k=2$ 时，真空经过最右的场算子成为一粒子态，时间间隔只带来相应的单粒子指数因子。因此期望恰是 $f_1^{\mathsf T}C_0e^{-(t_2-t_1)\Omega}f_2$，重现了第一章的两点核。此处已匹配固定模态数的全部多项式相关函数；若去掉空间截断，就要另行构造分布值场并控制所得的极限。

## 习题

<div data-mb-exercise="two-mode-creation-and-annihilation">

**3.1　先作用在第二模态，再作用在第一模态。** 若 $d=2$，以 $q_j^{\mathrm{op}}=\widehat\phi(\mathbf e_j)$ 记两个坐标场，求 $q_1^{\mathrm{op}}q_2^{\mathrm{op}}|1,0\rangle$，并给出所得每一项的能量。

</div>

<div data-mb-exercise="fourth-wick-polynomial-on-vacuum">

**3.2　隔离四粒子部分。** 对单模态令 $Q=\widehat\phi(1)$、$c=1/(2\omega)$。用 (3.1) 求 $c^2\mathrm{He}_4(q/\sqrt c)$，写出对应的 $Q$ 的多项式，及其在真空上的像。

</div>

<div data-mb-exercise="time-ordered-four-point-function">

**3.3　四个等距时刻的相关。** 对单模态取时刻 $0,s,2s,3s$（$s>0$），令 $\lambda=e^{-\omega s}$。只用 Fock 的作用公式，求 $\langle \mathbf0|Q e^{-sH}Q e^{-sH}Q e^{-sH}Q|\mathbf0\rangle$。

</div>

<div data-mb-exercise="one-mode-real-time-commutator">

**3.4　从欧氏衰减到实时间相位。** 对单模态，在 $\mathcal D$ 上定义 $Q(t)=e^{itH}Qe^{-itH}$，$t\in\mathbb R$，其中 $e^{itH}$ 是对角条目 $e^{it\varepsilon_n}$ 的酉算子。求 $[Q(t),Q(0)]$。

</div>

<div data-mb-exercise="occupation-cutoff-commutator">

**3.5　占据数截断的误差出现在哪一态？** 对单模态取 $N\in\mathbb N_0$，令 $P_{\le N}$ 为投影到 $|0\rangle,\dots,|N\rangle$ 的正交投影。在这个有限维子空间上定义 $a_N=P_{\le N}aP_{\le N}$、$a_N^\dagger=P_{\le N}a^\dagger P_{\le N}$，求 $[a_N,a_N^\dagger]$。查验其迹。

</div>

[查看习题解答](SOLUTIONS.md#第三章)
