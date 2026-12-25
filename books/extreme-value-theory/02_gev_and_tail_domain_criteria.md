# 第二章　尾部的形状决定最大值的刻度

指数样本的最大值在 $\log n$ 附近波动，均匀样本的最大值则在距上端点 $1/n$ 的位置波动。这不是两个互不相干的巧合：两例都选到了一个门槛，使平均约有一个样本越过它。现在要解决的是换了总体以后，怎样找到这个门槛，以及门槛向上或向下挪多少，才能让越界次数发生有意义的变化。

## 2.1 先算一份样本会不会越过

设 $X_1,X_2,\ldots$ 独立同分布，分布函数为 $F$。记
$$
M_n=\max_{1\le i\le n}X_i,\qquad
\bar F(t)=1-F(t)=\Pr(X_i>t).
$$
注意这里用的是严格越过；它与事件 $M_n\le t$ 正好互补到各个样本上。

**命题 2.1（尾概率判据）。** 对任意实阈值序列 $t_n$ 和 $\lambda\in[0,\infty]$，
$$
n\bar F(t_n)\longrightarrow\lambda
\quad\Longleftrightarrow\quad
\Pr(M_n\le t_n)\longrightarrow e^{-\lambda},
$$
其中 $e^{-\infty}=0$。

**证明。** 写 $p_n=\bar F(t_n)$。由命题 1.2，所求概率是 $(1-p_n)^n$。若 $np_n$ 有有限极限，则 $p_n\to0$ 且
$$
n\log(1-p_n)=-np_n+O(np_n^2)\longrightarrow-\lambda .
$$
若 $np_n\to\infty$，由 $(1-p_n)^n\le e^{-np_n}$，极限为零。反过来，若概率趋于正值，就必须有 $p_n\to0$，否则可在某个子序列上用 $(1-p_n)^n\le e^{-np_n}$ 得到零极限。于是可用 $-\log(1-p_n)/p_n\to1$ 将取对数后的极限还原成 $np_n$ 的极限；遇到 $p_n=0$ 时把这个比值按连续性记作 $1$。若概率趋于零但 $np_n$ 不趋于无穷，就有一条 $np_n$ 有界的子序列；再取它收敛的子序列，已证的正向结论给出一个正的概率极限，矛盾。

特别地，研究 $Z_n=(M_n-b_n)/a_n$（$a_n>0$）时，只需在 $t_n=b_n+a_n x$ 上求 $n\bar F(t_n)$ 的极限。门槛 $b_n$ 控制主要位置，$a_n$ 控制挪动门槛时尾概率变化的尺度。

## 2.2 把三个极限写成同一个族

**定义 2.2（广义极值分布及其形状参数）。** 对 $\xi\in\mathbb R$，当 $1+\xi x>0$ 时，记
$$
\tau_\xi(x)=
\begin{cases}
(1+\xi x)^{-1/\xi},& \xi\ne0,\\
e^{-x},&\xi=0,
\end{cases}
\qquad
G_\xi(x)=e^{-\tau_\xi(x)}.
$$
当 $\xi>0$，以 $G_\xi(x)=0$ 补齐 $x\le-1/\xi$；当 $\xi<0$，以 $G_\xi(x)=1$ 补齐 $x\ge-1/\xi$。称 $G_\xi$ 为标准广义极值分布（GEV）的分布函数。若存在 $a_n>0,b_n$ 使 $(M_n-b_n)/a_n$ 依分布收敛到 $G_\xi$，就称 $F$ 处于它的最大值吸引域。

在定义区间内，$\tau_\xi$ 严格递减，因此 $G_\xi$ 严格递增；按端点极限补齐后，$G_\xi$ 在全部实轴上连续，且具有分布函数的两个端极限。$\xi=0$ 是第一章的 Gumbel 分布；另外两种常用标度如下。

- 若 $\alpha>0$，分布函数 $e^{-y^{-\alpha}}$（$y>0$，左侧补 $0$）是 Fréchet 型，令 $x=\alpha(y-1)$ 就得到 $\xi=1/\alpha$ 的标准 GEV。
- 分布函数 $e^{-(-y)^\alpha}$（$y<0$，右侧补 $1$）是最大值问题中的反向 Weibull 型，令 $x=\alpha(y+1)$ 就得到 $\xi=-1/\alpha$ 的标准 GEV。这里是负的端点偏差，不是通常取非负值的 Weibull 随机变量。

下面证明三个可直接验证的充分判据。经典极值类型定理还说明：独立同分布样本的最大值若经正斜率的仿射归一化得到非退化极限，该极限必在某个 $G_\xi$ 的位置–尺度族中。这个穷尽性结论在此只作背景，不由下面的充分性论证推出。

## 2.3 幂律尾与有限上端点

**定义 2.3（尾部分位）。** 记 $r=\sup\{u:F(u)<1\}\in\mathbb R\cup\{+\infty\}$ 为右端点。为简化分位点的写法，以下判据假设 $\bar F$ 在靠近 $r$ 的左侧尾区正、连续、严格递减，并在 $u\uparrow r$ 时趋于零。对充分大的实数 $t>1$，令 $U(t)$ 为尾区中满足 $\bar F(U(t))=1/t$ 的唯一点，记整数时刻的 $U(n)$ 为 $U_n$。存在唯一性来自介值定理及严格递减。尾区任何固定点的尾概率为正，所以 $U(t)$ 最终在该点右侧，且 $U(t)\uparrow r$。对尾区中的任一充分高阈值 $u$，取 $t=1/\bar F(u)$ 便有 $u=U(t)$。

**定理 2.4（两个幂律判据）。** 设定义 2.3 的尾部假设成立，且 $\alpha>0$。

1. 若 $r=\infty$，并且对每个 $x>0$ 有
   $$
   \frac{\bar F(tx)}{\bar F(t)}\longrightarrow x^{-\alpha}\qquad(t\to\infty),
   $$
   则 $M_n/U_n$ 依分布收敛到 Fréchet 型，因而 $F$ 处于标准 $G_{1/\alpha}$ 的吸引域。
2. 若 $r<\infty$，令 $R(t)=\bar F(r-t)$（$t>0$）。若对每个 $x>0$ 有
   $$
   \frac{R(tx)}{R(t)}\longrightarrow x^\alpha\qquad(t\downarrow0),
   $$
   则令 $d_n=r-U_n$，$(M_n-r)/d_n$ 依分布收敛到反向 Weibull 型，因而 $F$ 处于标准 $G_{-1/\alpha}$ 的吸引域。

**证明。** 对第一种情况，$U_n$ 充分大时为正。固定 $x>0$，代 $t=U_n$ 得 $n\bar F(U_n x)\to x^{-\alpha}$。命题 2.1 算出在 $x>0$ 的极限；若 $x\le0$，则该处的分布函数值不超过任一正的 $\epsilon$ 处的值，取上极限再令 $\epsilon\downarrow0$，得极限为零。用定义 2.2 中的仿射换元，可取 $a_n=U_n/\alpha,b_n=U_n$ 得标准 GEV。

对第二种情况，$d_n>0$ 且 $d_n\to0$，$R(d_n)=1/n$。固定 $x<0$，有
$$
n\bar F(r+d_nx)=\frac{R((-x)d_n)}{R(d_n)}\longrightarrow(-x)^\alpha.
$$
调用命题 2.1 得左侧极限；在 $x\ge0$ 时，阈值至少为右端点，概率为 $1$。仿射换元可取 $a_n=d_n/\alpha,b_n=r-d_n$ 得标准 GEV。

**例题 2.5（两个显式分位）。** 若 $\bar F(t)=(1+t)^{-\alpha}$ 对 $t\ge0$ 成立，则 $U_n=n^{1/\alpha}-1$，尾比趋于 $x^{-\alpha}$，最大值的尺度是 $n^{1/\alpha}$。若 $r$ 有限、$c>0$，$X=r-cU^{1/\alpha}$，其中 $U$ 在 $[0,1]$ 均匀，则对 $0<t<c$，$R(t)=(t/c)^\alpha$，因此 $d_n=c n^{-1/\alpha}$。第二个例子的最大值不是发散，而是在缩小的距离内逼近 $r$；两种尺度分别是 $n^{1/\alpha}$ 与 $n^{-1/\alpha}$。

## 2.4 尾部移动一个局部刻度

**定理 2.6（Gumbel 的局部尾比判据）。** 设定义 2.3 的尾部假设成立。若在尾区有正函数 $w(t)>0$，且对每个固定 $x\in\mathbb R$，
$$
\frac{\bar F(t+w(t)x)}{\bar F(t)}\longrightarrow e^{-x}\qquad(t\uparrow r),
$$
则 $(M_n-U_n)/w(U_n)$ 依分布收敛到标准 $G_0$。

**证明。** 在所给尾比中取 $t=U_n$，分母为 $1/n$，因此 $n\bar F(U_n+w(U_n)x)\to e^{-x}$。由命题 2.1，归一化最大值的分布函数趋于 $e^{-e^{-x}}$，而这在每个实数 $x$ 处连续，故得到依分布收敛。

**例题 2.7（正态最大值的移动尺度）。** 取 $F=\Phi$ 为标准正态分布函数，令 $\phi(t)=(2\pi)^{-1/2}e^{-t^2/2}$。对 $t>0$，由 $\phi'(s)=-s\phi(s)$ 作分部积分，
$$
\bar\Phi(t)=\frac{\phi(t)}{t}-\int_t^\infty\frac{\phi(s)}{s^2}\,ds.
$$
积分项介于 $0$ 与 $\bar\Phi(t)/t^2$ 之间，所以
$$
\frac{t}{1+t^2}\phi(t)\le\bar\Phi(t)\le\frac{\phi(t)}{t},
\qquad
\bar\Phi(t)=\frac{\phi(t)}{t}(1+O(t^{-2})).
$$
选 $w(t)=1/t$。固定 $x$ 后，$t+x/t$ 充分大且为正，因此将尾估计用在分子与分母：
$$
\frac{\bar\Phi(t+x/t)}{\bar\Phi(t)}
=\frac{t}{t+x/t}\,e^{-x-x^2/(2t^2)}(1+O(t^{-2}))\longrightarrow e^{-x}.
$$
定理 2.6 适用。精确尾分位 $U_n$ 满足
$$
\log n=\tfrac12 U_n^2+\log U_n+\tfrac12\log(2\pi)+O(U_n^{-2}),
$$
故 $U_n\sim\sqrt{2\log n}$，而波动的尺度是 $1/U_n$。只记住中心的首项还不够，中心误差必须和这个小尺度比较；练习 2.4 会把缺掉的修正算出来。

右端点有限不意味着一定落入反向 Weibull 型，因为尾概率可能比任何幂更快地衰减。练习 2.3 计算了一个这样仍属 Gumbel 的总体。本章使用的证据是尾比，不只是端点有无或数据是否在外观上接近正态。

## 继续阅读

[第三章](03_poisson_exceedances_and_pareto_excesses.md)用实参数 $t$ 的尾分位把最大值吸引域接到任意高阈值的超额分布。

- Laurens de Haan、Ana Ferreira，[Extreme Value Theory: An Introduction](https://link.springer.com/book/10.1007/0-387-34471-3)，第一部分给出极值类型定理以及上述吸引域判据的更一般版本。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1（越界概率太小或太大）。** 对阈值列 $t_n$，若 $\bar F(t_n)\sim c n^{-\beta}$，其中 $c,\beta>0$，分别求 $\beta<1$、$\beta=1$、$\beta>1$ 时 $\Pr(M_n>t_n)$ 的极限。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2（幂律外面的对数因子）。** 设 $\bar F(t)=1$（$t<1$），及 $\bar F(t)=(1+\log t)/t^2$（$t\ge1$）。证明它满足指数为 $-2$ 的无穷端尾比条件。令 $c_n=\sqrt{n\log n/2}$，证明 $n\bar F(c_n)\to1$，直接求 $M_n/c_n$ 的极限，并说明为何只用 $\sqrt n$ 作尺度不够。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3（有限端点的 Gumbel 例子）。** 令 $\bar F(t)=\exp(-1/(1-t))$（$t<1$），$\bar F(t)=0$（$t\ge1$）。求 $U_n$。验证 $w(t)=(1-t)^2$ 满足定理 2.6 的条件，并写出具体的 Gumbel 归一化。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4（正态中心化需要再减一项）。** 对标准正态取
$$
s_n=\sqrt{2\log n},\qquad b_n=s_n-\frac{\log\log n+\log(4\pi)}{2s_n}.
$$
用例题 2.7 的尾估计，证明 $n\bar\Phi(b_n)\to1$，并求 $s_n(M_n-b_n)$ 的极限分布。再证明若把 $b_n$ 直接改成 $s_n$，同样的放大倍数不能得到这个极限。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5（GEV 的最大稳定性）。** 对每个整数 $m\ge1$，找出 $A_m>0,B_m$ 使
$$
G_\xi(A_mx+B_m)^m=G_\xi(x)
$$
在整条实轴上成立。解释该式对 $m$ 个独立标准 GEV 随机变量的最大值意味着什么。

</div>
