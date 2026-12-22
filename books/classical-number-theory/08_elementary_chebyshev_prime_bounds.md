# 第八章　从中央二项式系数估计素数个数

第一章说明素数不会在某处全部用尽，却没告诉我们从 $1$ 数到 $x$ 大约能遇到多少个。把 $2n$ 个位置分给两组，每组恰好 $n$ 个位置，共有 $\binom{2n}{n}$ 种选法。这个组合数与素数有一处直接的联系：任何介于 $n$ 和 $2n$ 之间的素数只在分子的阶乘中出现，不会被分母的两个 $n!$ 抵消。连同较小素数的各次幂一起记账，就能用这个普通的组合数给出素数个数的上下界。

## 8.1 三种计数，各自记什么

以下对数都取自然对数，$p$ 默认为素数。对实数 $x\ge1$，定义
$$
\pi(x)=\#\{p:p\le x\},\qquad
\theta(x)=\sum_{p\le x}\log p,\qquad
\psi(x)=\sum_{\substack{p^k\le x\\k\ge1}}\log p.
$$
$\theta$ 按 $\log p$ 给素数加权。$\psi$ 还逐一计入 $p^2,p^3,\ldots$，每次仍加 $\log p$，不是加 $\log(p^k)$。也可写 $\psi(x)=\sum_{n\le x}\Lambda(n)$，其中若 $n=p^k$（$k\ge1$），则 $\Lambda(n)=\log p$；其他情形取 $\Lambda(n)=0$，包括 $n=1$。

**命题 8.1（高次素幂的贡献）。** 对 $x\ge2$，
$$
0\le\psi(x)-\theta(x)\le\sqrt{x}\log x.
$$

**证明。** 差值只记录指数 $k\ge2$ 的素幂，所以涉及的素数都不超过 $\sqrt{x}$。固定一个这样的 $p$，所有 $p^k\le x$ 的指数个数至多是 $\log x/\log p$，乘上每次的权 $\log p$，其总贡献至多为 $\log x$。这样的素数至多有 $\lfloor\sqrt{x}\rfloor$ 个，因为它们本身是整数。两个界相乘即得结论。

因此，若能证明 $\psi(x)$ 是线性量级，那么高次素幂所加的 $O(\sqrt{x}\log x)$ 不会左右主量级。保留它们的价值在于：阶乘中的同一个素数常会不止出现一次。

## 8.2 用一个二项式系数同时夹住两边

记 $v_p(m)$ 为正整数 $m$ 的素因子分解中 $p$ 的指数。对阶乘，
$$
v_p(m!)=\sum_{k\ge1}\left\lfloor\frac{m}{p^k}\right\rfloor.
$$
这是把每个因子 $1\le j\le m$ 对 $v_p(m!)$ 的贡献换一种次序计数：若 $j$ 恰含 $r$ 个因子 $p$，它在 $k=1,\ldots,r$ 的清单上各被数一次。

**引理 8.2（中央二项式系数的夹逼）。** 对每个正整数 $n$，令 $B_n=\binom{2n}{n}$。则
$$
\psi(2n)-\psi(n)\le\log B_n\le\psi(2n),
\qquad
2n\log2-\log(2n+1)\le\log B_n\le 2n\log2.
$$

**证明。** 阶乘公式给出
$$
v_p(B_n)=\sum_{k\ge1}
\left(\left\lfloor\frac{2n}{p^k}\right\rfloor
      -2\left\lfloor\frac{n}{p^k}\right\rfloor\right).
$$
对任意实数 $t$，$\lfloor2t\rfloor-2\lfloor t\rfloor$ 只可能是 $0$ 或 $1$：它就是 $\lfloor2(t-\lfloor t\rfloor)\rfloor$。若 $n<p^k\le2n$，相应的一项必为 $1$；若 $p^k>2n$，则相应的一项为 $0$。于是给该式乘以 $\log p$ 后对所有素数求和，左端等于 $\log B_n$，贡献至少覆盖 $n$ 与 $2n$ 之间的所有素幂，也至多计入 $2n$ 以内的所有素幂各一次。这证明第一组不等式。

另一方面，二项式定理给出 $4^n=\sum_{j=0}^{2n}\binom{2n}{j}$。相邻项之比为 $(2n-j)/(j+1)$，当 $j<n$ 时大于一，当 $j\ge n$ 时小于一。因此 $B_n$ 是这 $2n+1$ 项中最大的一项，介于它们的平均值 $4^n/(2n+1)$ 与总和 $4^n$ 之间。取对数得第二组不等式。

**例题 8.3（保留素幂会多哪些项）。** 当 $n=5$，$B_5=252$，其素因子贡献给出 $\log B_5=2\log2+2\log3+\log7$。$\psi(10)-\psi(5)$ 除了素数 $7$，还包括 $8=2^3$ 与 $9=3^2$，所以是 $\log7+\log2+\log3=\log42$。这个例子中，$\log B_5$ 的确比区间内的贡献大；额外的一次 $\log2$ 和一次 $\log3$ 都来自较低次幂的取整差。

## 8.3 从相邻的两倍区间到整体的数量级

**定理 8.4（切比雪夫的素数计数界）。** 存在正常数 $c,C$，使得对一切充分大的实数 $x$，
$$
c\,\frac{x}{\log x}\le\pi(x)\le C\,\frac{x}{\log x}.
$$
具体地，充分大时可取 $c=(\log2)/2$；对所有 $x\ge2$，可取 $C=1+8\log2$。

**证明。** 先求 $\psi$ 的上界。引理 8.2 给出 $\psi(2n)-\psi(n)\le2n\log2$。对 $n=2^j$、$j=0,\ldots,m-1$ 逐项求和，得到
$$
\psi(2^m)\le (2^{m+1}-2)\log2
$$
（$\psi(1)=0$）。给定 $x\ge2$，选最小的二的幂 $2^m\ge x$，则 $2^m<2x$，由单调性得 $\psi(x)\le 4x\log2$。

为取下界，选 $n=\lfloor x/2\rfloor$。用引理 8.2 的另一侧，
$$
\psi(x)\ge\psi(2n)\ge\log B_n
\ge 2n\log2-\log(2n+1)
\ge (x-2)\log2-\log(x+1).
$$
与命题 8.1 合用便有 $\theta(x)\ge(\log2)x-O(\sqrt{x}\log x)$，因而充分大时 $\theta(x)\ge cx$。由于每个 $p\le x$ 的权 $\log p$ 都不超过 $\log x$，$\pi(x)\log x\ge\theta(x)$，给出下界。

求上界则不能直接将最后一个不等式倒过来。把素数分成 $p\le\sqrt{x}$ 和 $p>\sqrt{x}$ 两部分：第一部分不超过 $\sqrt{x}$ 个；第二部分每个权大于 $(\log x)/2$。因此
$$
\pi(x)\le\sqrt{x}+\frac{2\theta(x)}{\log x}
\le\sqrt{x}+8\log2\,\frac{x}{\log x}.
$$
对 $x>1$，$\log x/\sqrt{x}$ 的最大值是 $2/e<1$（求导得极大点 $x=e^2$），所以 $\sqrt{x}\le x/\log x$。即得所述上界。

关于这套初等夹逼，可并读 [Noam Elkies 的切比雪夫方法讲义](https://people.math.harvard.edu/~elkies/M229.18/chebi.pdf)。

## 8.4 要确定首项，还缺哪一步

**命题 8.5（带权计数与不带权计数的换算）。** 对实数 $x\ge2$，
$$
\pi(x)=\frac{\theta(x)}{\log x}
      +\int_2^x\frac{\theta(t)}{t(\log t)^2}\,\mathrm dt,
\qquad
\pi(x)=\frac{\theta(x)}{\log x}+O\!\left(\frac{x}{(\log x)^2}\right).
$$
因此 $\pi(x)\log x/x\to1$、$\theta(x)/x\to1$ 和 $\psi(x)/x\to1$ 三个断言等价。

**证明。** 对每个 $p\le x$，由基本微积分公式，
$$
\frac1{\log p}=\frac1{\log x}+\int_p^x\frac{\mathrm dt}{t(\log t)^2}.
$$
乘以 $\log p$ 再对 $p\le x$ 求和。积分之和是有限和，交换求和积分次序后，在给定 $t$ 处参与的权恰为 $\sum_{p\le t}\log p=\theta(t)$，得第一个公式。该积分的 $t$ 下界为 $2$，所以在 $x=2$ 时它是零，端点的那个素数仍由第一项保留。

由定理 8.4 证明中的 $\theta(t)\le4t\log2$，可将余项界为常数乘 $\int_2^x\mathrm dt/(\log t)^2$。当 $x\ge4$，在 $t=\sqrt{x}$ 分拆：前半段不超过 $\sqrt{x}/(\log2)^2$，后半段不超过 $4x/(\log x)^2$。由于 $\sqrt{x}=O(x/(\log x)^2)$，得第二个式子；对 $2\le x<4$ 调整常数即可。两边乘 $\log x/x$ 后，第一与第二个极限断言只差一个趋于零的项。再用命题 8.1，第二与第三个之间也只差 $O(\log x/\sqrt{x})$。

这解释了为何研究 $\psi$ 有用：阶乘给出了它的初等表示，而若进一步知道 $\psi(x)=x+o(x)$，便能完全确定 $\pi(x)$ 的首项。定理 8.4 只把比例夹在两个固定正数之间，不能把其中任一个界当成素数定理的证明。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 用引理 8.2 证明中的取整差计算 $B_5$ 在 $p=2,3,5,7$ 处的指数。再分别求出 $\exp(\psi(5))$ 与 $\exp(\psi(10))$，用整数而不是近似对数检验 $\psi(10)-\psi(5)\le\log B_5\le\psi(10)$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 对每个正整数 $n$，证明 $\pi(2n)-\pi(n)\le 2n\log2/\log(n+1)$。说明这个不等式为什么不能单独保证 $(n,2n]$ 中存在素数。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 证明
$$
\psi(x)-\theta(x)=\sum_{k=2}^{\lfloor \log x/\log2\rfloor}\theta(x^{1/k})
=\theta(\sqrt{x})+O(x^{1/3}\log(2x)),
$$
并用已知的线性上界推出 $\psi(x)-\theta(x)=O(\sqrt{x})$。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 证明 $\log(m!)=\sum_{d\le m}\Lambda(d)\lfloor m/d\rfloor$。用 $\psi(m)=O(m)$ 和对 $\log t$ 的积分比较推出 $\sum_{n\le x}\Lambda(n)/n=\log x+O(1)$；再证明删去高次素幂后，$\sum_{p\le x}\log p/p$ 仍等于 $\log x+O(1)$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 用练习 8.4 的素数对数权重估计与命题 8.5 的求和方法，证明
$$
\sum_{p\le x}\frac1p=\log\log x+M+O(1/\log x)
$$
对某个实常数 $M$ 成立，并写出一个收敛积分来表示该常数。

</div>
