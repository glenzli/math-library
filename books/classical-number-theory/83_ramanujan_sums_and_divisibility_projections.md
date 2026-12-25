# 第八十三章　Ramanujan 和：只保留既约频率，怎样识别整除

把一个模六的数列分成周期为一、二、三、六的部分时，周期为六的一部分不应该再包含周期二或三的振荡。指数函数 $e^{2\pi i an/6}$ 的最小正周期是 $6/\gcd(a,6)$，因此只有分子 $a$ 与六互素的频率属于真正的新层。将这些频率相加，所得数列居然只取整数值，并且恰好能把整除关系拆成相互正交的层。所需先修是[莫比乌斯反演](06_mobius_inversion_and_squarefree_count.md)及有限几何级数。

## 83.1 从完整余数系到既约余数系

记 $e(t)=\exp(2\pi i t)$。对正整数 $q$ 和任意整数 $n$，定义 **Ramanujan 和**
$$
 c_q(n)=\sum_{\substack{0\le a<q\\\gcd(a,q)=1}}e(an/q).
$$
这里 $\gcd(0,1)=1$，故 $c_1(n)=1$。改变剩余类代表不会改变指数项，且 $c_q(n+q)=c_q(n)$。替换 $a$ 为 $-a$ 的剩余类会将全部指数项共轭，所以 $c_q(n)$ 为实数且 $c_q(-n)=c_q(n)$。用 $\varphi(q)$ 表示既约剩余类数，三角不等式给 $|c_q(n)|\le\varphi(q)$。

相对地，完整余数系的和可直接算出：
$$
 S_q(n)=\sum_{0\le a<q}e(an/q)=q\,\mathbf 1_{q\mid n}.
 \tag{83.1}
$$
若 $q\mid n$，每项为一；否则公比 $e(n/q)\ne1$ 而它的 $q$ 次幂是一，几何级数为零。符号 $\mathbf 1_E$ 为条件 $E$ 成立时的一、不成立时的零。

**命题 83.1（整除投影的分解）。** 对 $q\ge1$、$n\in\mathbb Z$，
$$
 \sum_{d\mid q}c_d(n)=q\,\mathbf 1_{q\mid n},
 \qquad
 c_q(n)=\sum_{d\mid\gcd(q,n)}d\,\mu(q/d).
 \tag{83.2}
$$

**证明。** 将 $0\le a<q$ 的分数 $a/q$ 约到既约分母 $d$。对于每个 $d\mid q$，分母变为 $d$ 的 $a$ 恰对应 $a=(q/d)b$，其中 $0\le b<d$ 且 $\gcd(b,d)=1$；$a=0$ 归到 $d=1$。因此 $S_q(n)=\sum_{d\mid q}c_d(n)$。固定 $n$ 对分母变量作莫比乌斯反演，得 $c_q(n)=\sum_{d\mid q}\mu(q/d)S_d(n)$，再代入 (83.1)。这里 $n=0$ 时用 $\gcd(q,0)=q$，同一公式仍适用。证毕。

由 (83.2)，整数值性质以及只依赖 $\gcd(q,n)$ 都来自有限除数和，不必为每个 $q$ 分别化简根式。

## 83.2 素数幂与模六的一整周期

设 $p$ 为素数，$k\ge1$。在 (83.2) 中只有 $d=p^k$ 与 $d=p^{k-1}$ 可能非零，所以
$$
 c_{p^k}(n)=p^k\mathbf 1_{p^k\mid n}-p^{k-1}\mathbf 1_{p^{k-1}\mid n}.
 \tag{83.3}
$$
特别地，若 $p^k\mid n$，值为 $\varphi(p^k)=p^k-p^{k-1}$；若 $p^{k-1}\mid n$ 而 $p^k\nmid n$，值为 $-p^{k-1}$；若 $p^{k-1}\nmid n$，值为零。$k=1$ 时第三种情形不会出现。

**命题 83.2（分母的乘法性）。** 固定 $n\in\mathbb Z$。若正整数 $u,v$ 互素，则 $c_{uv}(n)=c_u(n)c_v(n)$。

**证明。** 每个 $d\mid\gcd(uv,n)$ 唯一分成 $d=d_1d_2$，其中 $d_1\mid\gcd(u,n)$、$d_2\mid\gcd(v,n)$。由于 $u/d_1$ 与 $v/d_2$ 互素，$\mu(uv/d)=\mu(u/d_1)\mu(v/d_2)$。代入 (83.2)，有限和恰为两个因子和之积。证毕。

例如，$c_6=c_2c_3$。由 (83.3) 逐列相乘便得到下表，而不需要直接相加两个六次单位根：

| $n\pmod 6$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $c_2(n)$ | $1$ | $-1$ | $1$ | $-1$ | $1$ | $-1$ |
| $c_3(n)$ | $2$ | $-1$ | $-1$ | $2$ | $-1$ | $-1$ |
| $c_6(n)$ | $2$ | $1$ | $-1$ | $-2$ | $-1$ | $1$ |

把同一列中的 $1,c_2,c_3,c_6$ 相加，只有第一列得到六，其余列都得到零。这是 (83.2) 的一个完整周期。

## 83.3 不同分母的平均正交

令 $L$ 为正整数。对两个 $L$ 周期的复数列 $F,G$，定义
$$
 \langle F,G\rangle_L=\frac1L\sum_{n=0}^{L-1}F(n)\overline{G(n)}.
$$
取 $q,r$ 都整除 $L$。若 $a/q$、$b/r$ 是位于 $[0,1)$ 的既约频率（包含分母一的零频率），则 $L(a/q-b/r)$ 为整数。因此 (83.1) 对差频率给出
$$
 \frac1L\sum_{n=0}^{L-1}e\bigl(n(a/q-b/r)\bigr)
 =
 \begin{cases}
 1,&a/q=b/r,\\
 0,&a/q\ne b/r .
 \end{cases}
$$
两个频率相等就意味着既约分母和分子分别相同。展开内积并数对角项，得
$$
 \langle c_q,c_r\rangle_L
 =
 \begin{cases}
 \varphi(q),&q=r,\\
 0,&q\ne r.
 \end{cases}
 \tag{83.4}
$$
特别地，$q>1$ 时 $c_q$ 的平均数为零，但平均平方为 $\varphi(q)$；表中的 $c_6$ 行平均平方就是 $(4+1+1+4+1+1)/6=2$。

这不仅能核对有限展开，还能反过来求系数。若 $F=\sum_{d\mid L}A_d c_d$，则 $A_q=\langle F,c_q\rangle_L/\varphi(q)$，因为其余项在内积下消失。例如 $F(n)=\mathbf 1_{6\mid n}$ 的模六内积为 $\overline{c_q(0)}/6=\varphi(q)/6$，所以所有 $q\mid6$ 的系数同为 $1/6$，恰为 (83.2) 除以六。对无限多个整除条件求和时，形式上的同类拆分还不够：要先说明逐点求和和取平均分别何时合法。

## 习题

<div data-mb-exercise="ch83-ex01">

列出 $n=0,1,\ldots,11$ 时 $c_{12}(n)$ 的值。直接用这张表核对它的周期平均与平均平方。

</div>

<div data-mb-exercise="ch83-ex02">

设 $g=\gcd(q,n)$，证明
$$
 c_q(n)=\mu(q/g)\frac{\varphi(q)}{\varphi(q/g)}.
$$
说明该写法如何同时处理 $n=0$ 和 $q=1$。

</div>

<div data-mb-exercise="ch83-ex03">

证明 $c_q$ 作为定义在 $\mathbb Z$ 上的数列，最小正周期恰为 $q$。提示：若 $T$ 是一个正周期，把 $c_q(n+T)-c_q(n)$ 与频率 $e(n/q)$ 作模 $q$ 的内积；将 $q=1$ 单独处理。

</div>

<div data-mb-exercise="ch83-ex04">

令 $q,r\mid L$，$u,v\in\mathbb Z$。求 $c_q(n-u)$ 和 $c_r(n-v)$ 的模 $L$ 内积，并求 $q=r=L=6,u=1,v=3$ 时的值。解释同分母而不同平移不一定正交。

</div>

<div data-mb-exercise="ch83-ex05">

对 $L$ 周期数列定义卷积
$$
 (F*G)(n)=\frac1L\sum_{m=0}^{L-1}F(m)G(n-m).
$$
证明若 $q,r\mid L$，则 $c_q*c_r=0$（$q\ne r$）或 $c_q*c_q=c_q$。用 $L=6$ 算出 $\mathbf 1_{2\mid\cdot}*\mathbf 1_{3\mid\cdot}$，再用模六逐项计数说明为什么结果不依赖 $n$。

</div>
