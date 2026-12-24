# 第三十七章　集合分块、Poisson 矩与 Touchard 根

同样是把一批标号分组，「把新标号放进某个旧组」与「让它自成一组」对组数的贡献不同：前者的选择数是当前组数，后者增加一个权。把这两件事写到同一个多项式里，不仅能快速生成分组数，还会出现一个看似无关的现象：Poisson 变量的普通幂次矩，正好就是这些分组多项式。

## 37.1 一个标号有两种插入方式

记 $S(n,k)$ 为把 $[n]$ 拆成 $k$ 个非空、无序块的种数，定义 Touchard 多项式

$$
B_n(x)=\sum_{k=0}^{n}S(n,k)x^k,\qquad B_0(x)=1.
$$

权 $x$ 加在每个块，而不加在每个元素上。给已有一个 $k$ 块的分割插入标号 $n+1$，要么把它放进某个既有块，共有 $k$ 种；要么生成一个独立块，权乘 $x$。因此

$$
B_{n+1}(x)=xB_n'(x)+xB_n(x).
$$

前一项中 $xB_n'$ 只乘旧块数，保留旧次数。指数生成函数也由[第五章](05_labelled_exponential_formula.md)的标号集合构造得到：

$$
\sum_{n\ge0}B_n(x)\frac{z^n}{n!}
=\exp\bigl(x(e^z-1)\bigr),
$$

因为块是一个非空标号集合，其指数级数是 $e^z-1$，外层块无序。比如 $B_2=x+x^2$，$B_3=x+3x^2+x^3$；后者的系数三是选出两元素块的三种方式。

## 37.2 把分块数换成 Poisson 变量的普通矩

对非负整数 $m$，将所有函数 $[n]\to[m]$ 按非空原像划分计数。若有 $k$ 个非空原像，先选一种 $k$ 块分割，再给各块分配互异的目标值，有 $(m)_{\underline k}=m(m-1)\cdots(m-k+1)$ 种。因此

$$
m^n=\sum_{k=0}^n S(n,k)(m)_{\underline k}.
$$

取零次幂在 $m=0$ 时为一，对应空函数。

**命题 37.1（Dobiński 型矩公式）。** 若 $M$ 服从参数 $\theta\ge0$ 的 Poisson 分布，则

$$
\mathbb E M^n=B_n(\theta)
=e^{-\theta}\sum_{m\ge0}\frac{m^n\theta^m}{m!}.
$$

**证明。** 当 $\theta>0$，计算下降阶乘矩时，$m\ge k$ 项中的 $(m)_{\underline k}$ 将分母 $m!$ 化为 $(m-k)!$，平移下标就得 $\mathbb E (M)_{\underline k}=\theta^k$。上述分块恒等式只涉及有限个 $k$，取期望得到 $\mathbb E M^n=\sum_k S(n,k)\theta^k$；直接用 Poisson 概率写出该期望即是第二个等号。$\theta=0$ 时 $M=0$ 几乎必然，按同样的零次幂约定成立。

这里的无穷和收敛：固定 $n,\theta$ 时，$m^n$ 的增长被分母 $m!$ 压住，相邻项比值趋零。取 $\theta=1$ 就得到普通 Bell 数的 Dobiński 公式。它并不是把分割的每个块直接当成一个 Poisson 随机变量，而是由函数原像和下降阶乘矩配对得到。

## 37.3 根的交错给出独立 Bernoulli 的分布表示

**定理 37.2（Touchard 实零点）。** 对 $n\ge1$，$B_n$ 的根均为单实根：一个在零，其余严格为负。$B_{n+1}$ 的负根有一个在 $B_n$ 最小根的左侧，在 $B_n$ 每两个相邻根之间各有一个。

**证明。** $B_1=x$ 已满足结论。设 $p=B_n$，把根排作 $\alpha_1<\cdots<\alpha_n=0$。$p$ 首项系数为一；在 $\alpha_i$ 处，$p+p'$ 的符号为 $p'(\alpha_i)$ 的符号，即 $(-1)^{n-i}$。相邻根上的符号相反，所以 $p+p'$ 在每个相邻区间内至少有一个根。此外，$p+p'$ 的次数为 $n$ 且首项系数仍为一；在充分负的 $x$ 处符号为 $(-1)^n$，与在 $\alpha_1$ 处相反，故最左侧还至少有一个根。已经找到 $n$ 个互不相同的负根，按次数恰好如此，全为单根。将其乘以 $x$ 就得到 $B_{n+1}$，额外的零根也为单根。

若以 $\theta^{\#\text{块}}$ 为权、$\theta>0$，在所有 $[n]$ 分割中按归一化权抽一个，记块数为 $K$。写 $B_n(x)=\prod_i(x+\lambda_i)$，其中 $\lambda_i\ge0$，一项等于零。则

$$
\mathbb E z^K=\frac{B_n(\theta z)}{B_n(\theta)}
=\prod_i\bigl((1-p_i)+p_i z\bigr),
\qquad p_i=\frac{\theta}{\theta+\lambda_i}.
$$

故块数在**分布上**等于一组独立 Bernoulli 随机变量之和，零根对应那项恒为一。不应解读为一个真实分割里的各个块是否出现都相互独立：这是总块数的分布分解，不给块逐个编号，也不声明它们独立。

## 练习

<div data-mb-exercise="ch37-ex01">

由递推算 $B_4(x)$，再求 $\sum_{m\ge0}m^4/m!$。请区分 $B_4(1)$ 与这个未归一化的和。

</div>

<div data-mb-exercise="ch37-ex02">

求 $B_3(x)$ 的全部根，与 $B_2$ 的根直接比较。不要把两者共享的零根算进严格交错区间。

</div>

<div data-mb-exercise="ch37-ex03">

设 $n=3,\theta=1$，求块数的概率表、均值与方差。再从上一节的 Bernoulli 表示核对方差。

</div>

<div data-mb-exercise="ch37-ex04">

若 $M\sim\operatorname{Poisson}(\theta)$ 且 $a$ 为非负整数，证明
$$
\mathbb E\bigl[(M)_{\underline a}M^n\bigr]
=\theta^a\sum_{j=0}^{n}\binom{n}{j}a^{\,n-j}B_j(\theta).
$$
在 $\theta=1,a=1,n=2$ 时给出数值。

</div>

<div data-mb-exercise="ch37-ex05">

分别用块染两种颜色和指数生成函数证明
$$
B_n(x+y)=\sum_{j=0}^{n}\binom nj B_j(x)B_{n-j}(y).
$$
这里两种颜色是赋给整块，还是可以在一个块内任意混用？

</div>
