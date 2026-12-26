# 第一章　右近域与 Dickson 的二次构造

在有限域上，方程 $y=xm+b$ 描述一条斜率为 $m$ 的直线。把横坐标整体平移时，计算只用到 $(x+u)m=xm+um$。这项观察提示我们保留一个方向的分配律，同时保留非零元素的乘法群。下面从二次有限域扩张出发，按右因子的平方类改变乘法。构造仍能解两种一次乘法方程，却会改变某些和式和幂。最后在九个元素上把这种差别算出来。

## 1.1 保留哪一条分配律

**定义 1.1（右近域）。** 右近域 $N$ 的加法是有零元 $0$ 的交换群，$N^\times=N\setminus\{0\}$ 在乘法 $\star$ 下是单位为 $1$ 的群，$0$ 在乘法两侧吸收。要求**右分配律**
$$
(a+b)\star c=a\star c+b\star c .
$$
这里 $1\ne 0$。固定右因子 $c$ 得到加法映射 $R_c(a)=a\star c$。左分配律是 $a\star(b+c)=a\star b+a\star c$，需要单独检验。

设 $a,c\ne0$。乘法群给出 $a\star y=b$ 和 $x\star c=b$ 各自唯一的非零解（当 $b\ne0$）。当 $b=0$，由吸收律和乘法群的闭合性，唯一解为 $0$。因此 $R_c$ 和 $L_a(y)=a\star y$ 都是集合上的双射。$R_c$ 还是加法群自同构。

**命题 1.2（有限加法群的特征）。** 任意有限右近域的加法群是某个素域 $\mathbb F_p$ 上的有限维向量空间。

**证明。** 写 $n1$ 表示 $n$ 个 $1$ 的和。令 $n\ge2$ 为 $1$ 在加法群中的阶。若 $n=ab$ 且 $1<a,b<n$，右分配律给出 $(a1)\star(b1)=a(b1)=0$。两个因子都非零，矛盾。因此 $n=p$ 为素数。对任意 $x$，右分配律给出 $px=(p1)\star x=0$。用反复相加定义整数倍，再模 $p$，就得到 $\mathbb F_p$ 的标量乘法。$\square$

## 1.2 用右因子的平方类改变乘法

设 $q$ 是奇素数幂，取二次有限域扩张 $k=\mathbb F_q\subset F=\mathbb F_{q^2}$。这一构造用到有限域的存在。对 $a\in F$ 定义 $\sigma(a)=a^q$。若 $q=p^r$，特征 $p$ 下的二项式展开给出 $(a+b)^p=a^p+b^p$，迭代 $r$ 次即得 $\sigma$ 的加法性。它也保持乘法和单位，且是单射，因 $F$ 有限而是自同构。由 $F^\times$ 的阶知 $a^{q^2}=a$，所以 $\sigma^2=\mathrm{id}$。多项式 $X^q-X$ 至多有 $q$ 个根，而 $k$ 的每个元素都是根，故 $\sigma$ 的固定域恰为 $k$。

令 $H=(F^\times)^2$。域中平方映射的核为 $\{1,-1\}$，所以 $H$ 在 $F^\times$ 中的指数为 $2$。记 $\epsilon(c)=0$ 当 $c\in H$，$\epsilon(c)=1$ 当 $c\in F^\times\setminus H$。$\sigma$ 把平方映成平方，且是双射，故保留这两个陪集。保留原有加法，定义
$$
a\star c=
\begin{cases}
\sigma^{\epsilon(c)}(a)c,&c\ne0,\\
0,&c=0.
\end{cases}
\tag{1.1}
$$
乘在 $\sigma^{\epsilon(c)}(a)$ 后面的 $c$ 仍用 $F$ 的域乘法。

**定理 1.3（二次 Dickson 构造）。** 式 (1.1) 使 $F$ 成为右近域。

**证明。** 对非零 $c$，映射 $R_c$ 是 Frobenius 的一个幂再接原域的非零数乘，因此是加法自同构。对 $c=0$，它是零映射。故右分配律成立，且 $0$ 两侧吸收。

对非零 $b,c$，由 $\sigma$ 保留陪集可见 $\epsilon(b\star c)\equiv\epsilon(b)+\epsilon(c)\pmod 2$。下表逐项列出 $b,c$ 的四种可能，其中 $H'=F^\times\setminus H$。

| $b$ 所在陪集 | $c$ 所在陪集 | $b\star c$ 所在陪集 | $\sigma^{\epsilon(b\star c)}$ |
| --- | --- | --- | --- |
| $H$ | $H$ | $H$ | $\mathrm{id}$ |
| $H$ | $H'$ | $H'$ | $\sigma$ |
| $H'$ | $H$ | $H'$ | $\sigma$ |
| $H'$ | $H'$ | $H$ | $\mathrm{id}$ |

所以对每种组合，式 (1.1) 与 $\sigma^2=\mathrm{id}$ 给出
$$
\begin{aligned}
(a\star b)\star c
&=\sigma^{\epsilon(b)+\epsilon(c)}(a)\,\sigma^{\epsilon(c)}(b)c\\
&=\sigma^{\epsilon(b\star c)}(a)(b\star c)
=a\star(b\star c).
\end{aligned}
$$
若 $b$ 或 $c$ 为零，等号两侧都为零。由于 $1\in H$ 且 $\sigma(1)=1$，$1$ 是两侧单位。非零元的积非零。对任意 $c\ne0$，由 $R_c$ 的双射性取 $u$ 使 $u\star c=1$，再取 $v$ 使 $v\star u=1$。结合律给 $v=v\star(u\star c)=(v\star u)\star c=c$，从而 $c\star u=1$。这就证明了非零元在 $\star$ 下成群。$\square$

## 1.3 九元例子中的乘法和分配律

取 $F=\mathbb F_3[i]$，其中 $i^2=-1$。因为 $X^2+1$ 在 $\mathbb F_3$ 无根，这确实是九元域。原域中 $g=1+i$ 满足 $g^2=-i$、$g^4=-1$、$g^8=1$，所以 $g$ 的阶为 $8$。原域非零平方组成 $H=\{1,-i,-1,i\}$，而 $\sigma(i)=i^3=-i$。

**例 1.4（左分配律失效）。** $1$ 和 $i$ 都在 $H$，但 $1+i=g$ 不在 $H$。因此
$$
i\star(1+i)=(-i)(1+i)=1-i,\qquad
i\star 1+i\star i=i-1.
$$
两者在 $\mathbb F_3[i]$ 中不同。在 $\star$ 下还有 $g\star g=(1-i)(1+i)=-1$。计算幂时必须保持所用的乘法约定，因为原域中的 $g^2$ 是 $-i$。

一般 Dickson 构造也用 Frobenius 的幂和乘法群陪集，二次扩张时陪集只有两个。[MathWorld，Dickson Nearfield](https://mathworld.wolfram.com/DicksonNearfield.html)

## 习题

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 在任意右近域中证明 $R_c\circ R_b=R_{b\star c}$。对非零元 $c$，记 $c^{-1_\star}$ 为其乘法群逆元。证明 $c\mapsto R_{c^{-1_\star}}$ 是到加法群自同构群的单射群同态，其中后者的群运算是映射复合。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 在例 1.4 的九元右近域中，计算 $g\star(-g)$ 和 $(-g)\star g$，以及 $g$ 在近域乘法群中的阶。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 对一般奇数 $q$ 的二次构造，证明 $k^\times\subseteq H$。再证明对任意 $\lambda\in k$ 和 $a\in F$，$\lambda\star a=\lambda a$ 且 $a\star\lambda=a\lambda$。右边用原域乘法。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 对一般奇数 $q$ 的二次构造与任意 $u\in F\setminus k$，证明 $c\mapsto u\star c$ 关于 $k$-标量齐次，却不保持加法。可先在 $H$ 中找一个不在 $k$ 的元素。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 在右近域上定义 $a\diamond b=b\star a$。证明新乘法与原加法满足左分配律。用九元例子指出右分配律失效的一组具体元素。

</div>
