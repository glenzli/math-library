# 第五十九章　单纯形上的 Pólya 正系数证书

判断一个多元多项式是否在整个单纯形上严格为正，不能只检查有限个网格点上的正值，因为网格之间仍可能存在负值。在 Bernstein 基底下，所有基函数本身非负，因此若全部系数为正，就获得了覆盖整个定义域的直接证书。但给定一个实际严格为正的多项式，低次数下可能存在负的 Bernstein 系数。本章证明在足够高的次数升阶后这种困难会消失，并给出依赖原多项式系数和正性裕量的显式次数界。

## 59.1 齐次多项式和升阶系数

在标准 $d$ 维单纯形 $\Delta_d=\{x_i\ge0:\sum_{i=0}^d x_i=1\}$ 上考虑实齐次多项式

$$
p(x)=\sum_{|\beta|=r}c_\beta x^\beta,
$$

其中多重指标 $\beta=(\beta_0,\ldots,\beta_d)$、$|\beta|=\sum_i\beta_i$、$x^\beta=\prod_i x_i^{\beta_i}$。次数低于 $r$ 的非齐次多项式可先按项乘上适当次幂的 $\sum_i x_i$，变成在单纯形上取值不变的齐次多项式。对 $n\ge\max\{r,1\}$，记 $n$ 次 Bernstein 基函数为

$$
B_{n,\alpha}(x)=\binom n\alpha x^\alpha,\qquad|\alpha|=n,
$$

其中 $\binom n\alpha=n!/\prod_i\alpha_i!$。定义下降阶乘 $(k)_j=k(k-1)\cdots(k-j+1)$，约定 $(k)_0=1$、若 $j>k$ 则 $(k)_j=0$。由齐次多项式展开，

$$
x^\beta\left(\sum_i x_i\right)^{n-r}
=\sum_{|\alpha|=n}\frac{\prod_i(\alpha_i)_{\beta_i}}{(n)_r}\,B_{n,\alpha}(x).
$$

事实上在 $\alpha_i\ge\beta_i$ 时左端普通幂系数为 $\binom{n-r}{\alpha-\beta}$，除以 $\binom n\alpha$ 即得该比值；如果有 $\alpha_i<\beta_i$，两边相应系数都为零。于是多项式 $p$ 在单纯形上的 $n$ 次 Bernstein 系数精确为

$$
b^{(n)}_\alpha=\sum_{|\beta|=r}c_\beta\frac{\prod_i(\alpha_i)_{\beta_i}}{(n)_r}.
$$

值得注意的是，它们一般不等于网格采样值 $p(\alpha/n)$；后一组数对应另一种 Bernstein 逼近多项式，不是原函数的精确升阶表达。

## 59.2 系数与网格值的统一距离界

对于固定 $\alpha$，可将 $n$ 个编号对象着色，使第 $i$ 类共有 $\alpha_i$ 个。预先指定有 $r$ 位的颜色序列，其中第 $i$ 类出现 $\beta_i$ 次。独立均匀地有放回抽取 $r$ 次，设事件 $H$ 表示所得颜色序列恰为指定序列，事件 $D$ 表示抽出的编号没有重复。则

$$
\mathbb P(H)=\prod_i(\alpha_i/n)^{\beta_i},\qquad
\mathbb P(H\mid D)=\frac{\prod_i(\alpha_i)_{\beta_i}}{(n)_r}.
$$

因为 $n\ge r$，无碰撞事件概率正。由全概率公式，两概率之差的绝对值不超过 $\mathbb P(D^c)$；任意两次抽取的编号碰撞概率为 $1/n$，对所有抽取对取并界，得到

$$
\left|\frac{\prod_i(\alpha_i)_{\beta_i}}{(n)_r}
-\prod_i(\alpha_i/n)^{\beta_i}\right|\le\frac{r(r-1)}{2n}.
$$

若 $r=0$，两个表达式恒为一，误差为零。设 $A=\sum_{|\beta|=r}|c_\beta|$，对升阶系数的精确式逐项使用上界，便得到

$$
\max_{|\alpha|=n}\left|b^{(n)}_\alpha-p(\alpha/n)\right|
\le\frac{A r(r-1)}{2n}.
$$

这个估计与网格点的位置无关，因而在单纯形边界也成立；它还说明了为什么单独提高 Bernstein 表示的次数会改变系数，但不会改变所表示的函数。

## 59.3 Pólya 定理与显式条件

若 $p>0$ 在整个闭单纯形上成立，连续性与紧性给 $\mu=\min_{\Delta_d}p>0$。于是对任意整数 $n\ge\max\{r,1\}$ 且

$$
n>\frac{A r(r-1)}{2\mu},
$$

59.2 给每个 $b^{(n)}_\alpha\ge\mu-Ar(r-1)/(2n)>0$。等价地，在齐次多项式 $p(x)(\sum_i x_i)^{n-r}$ 的普通幂展开里，所有次数为 $n$ 的单项式系数严格为正，因为它们正是 $b^{(n)}_\alpha\binom n\alpha$。这就是 Pólya 正系数定理的一种定量证明。

反方向也清楚：若 $b^{(n)}_\alpha>0$ 对所有 $\alpha$ 成立，则基函数非负且和为一，所以

$$
p(x)=\sum_{|\alpha|=n}b^{(n)}_\alpha B_{n,\alpha}(x)
\ge\min_\alpha b^{(n)}_\alpha>0.
$$

因此系数正性本身是有效证书，而上面的次数条件只保证在严格正时最终能找到这样的证书；给定一个最小值下界的可靠数值，可以替代真实的 $\mu$ 计算充分次数。

## 59.4 非负但带零点的多项式

对一维单纯形 $x+y=1$，考虑 $p(x,y)=(x-y)^2$。它显然非负，但在 $x=y=1/2$ 取零。对 $n\ge2$ 和 $0\le k\le n$，其 Bernstein 系数为

$$
b^{(n)}_{k,n-k}
=\frac{k(k-1)-2k(n-k)+(n-k)(n-k-1)}{n(n-1)}
=\frac{(2k-n)^2-n}{n(n-1)}.
$$

若 $n$ 为偶数，取 $k=n/2$ 得 $-1/(n-1)<0$；若 $n$ 为奇数，取最接近 $n/2$ 的整数，得 $-1/n<0$。因此没有任何有限升阶次数能把这一个非负多项式的全部 Bernstein 系数都变成非负。严格正的假设在 Pólya 定理中不能不加修改地改成非负。

若增加严格正的齐次常数项 $\varepsilon(x+y)^2$，在单纯形上最小值变成 $\varepsilon>0$。每个 Bernstein 系数也恰好增加 $\varepsilon$；例如取 $\varepsilon=1/4$，$n=4$ 的中心系数仍为 $1/4-1/3<0$，而 $n=5$ 的最小系数为 $1/4-1/5>0$。这也说明 59.3 的充分次数界一般不是最优次数。

## 59.5 习题

<div data-mb-exercise="ch59-ex01">

从多项式的普通幂展开独立推导 $x^\beta$ 的升阶 Bernstein 系数，解释下降阶乘为零时的含义。

</div>

<div data-mb-exercise="ch59-ex02">

用抽取编号的碰撞事件证明 59.2 的精确统一误差界。说明 $r=0$ 和 $r=1$ 时误差为何实际为零。

</div>

<div data-mb-exercise="ch59-ex03">

在 $x+y=1$ 上取 $p=(x-y)^2+(x+y)^2/4$。计算 $A,\mu$，求 59.3 给出的一个整数充分次数，再通过精确系数检查 $n=4$ 和 $n=5$。

</div>

<div data-mb-exercise="ch59-ex04">

对 $p=(x-y)^2$，验证无论升阶至哪个 $n\ge2$，总存在负的 Bernstein 系数。说明这与原函数非负为何不矛盾。

</div>

<div data-mb-exercise="ch59-ex05">

在二维单纯形上考虑 $p(x)=x_0^2+x_1^2+x_2^2$，求其最小值、原齐次系数绝对值之和，以及 59.3 给出的一个充分次数。再判断二次、三次和四次 Bernstein 系数是否全部严格正。

</div>

[本章习题解答](SOLUTIONS.md#第五十九章)
