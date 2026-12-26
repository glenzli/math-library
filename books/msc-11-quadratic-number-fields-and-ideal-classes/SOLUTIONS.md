# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**解答 1.1。** $(3+\sqrt5)/2$ 的迹为 $3$，域范数为 $(9-5)/4=1$，所以它是代数整数且为单位。它的逆是共轭 $(3-\sqrt5)/2$。$(1+\sqrt2)/2$ 的迹为 $1$，但域范数为 $(1-2)/4=-1/4$，所以由定理 1.3 不是代数整数。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**解答 1.2。** 由于 $-7\equiv1\pmod4$，取 $\omega=(1+\sqrt{-7})/2$。它有迹 $1$、范数 $2$，所以 $f(X)=X^2-X+2$，判别式为 $1-8=-7$。利用 $\omega+\bar\omega=1$、$\omega\bar\omega=2$ 得
$$
 N_{K/\mathbb Q}(a+b\omega)=(a+b\omega)(a+b\bar\omega)=a^2+ab+2b^2 .
$$
因此 $2-\omega$ 的范数是 $4-2+2=4$，迹是 $4-(\omega+\bar\omega)=3$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**解答 1.3。** 乘以 $1+\sqrt5$ 把 $1$ 送到 $1+\sqrt5$，把 $\sqrt5$ 送到 $5+\sqrt5$。以像的坐标作列，矩阵为 $\begin{pmatrix}1&5\\1&1\end{pmatrix}$。它的特征多项式为 $(X-1)^2-5=X^2-2X-4$，因此 $1+\sqrt5$ 满足这个首一整方程。这里用列记录乘法作用，矩阵与引理证明采用的生成元行式互为转置，特征多项式相同。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**解答 1.4。** 高斯整数 $a+bi$ 的域范数为 $a^2+b^2$。单位的范数必须等于 $1$，故 $(a,b)$ 只能为 $(1,0),(-1,0),(0,1),(0,-1)$。这四个数都是单位，单位群由 $i$ 生成，阶为 $4$。$1+i$ 的范数为 $2$，所以不为单位；它在整基 $1,i$ 下的两个系数都是整数，或直接用它满足 $X^2-2X+2=0$ 核对整性。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**解答 1.5。** 令 $\omega=(1+\sqrt5)/2$，则 $\sqrt5=2\omega-1$。故 $\mathbb Z[\sqrt5]$ 在整基坐标中正是 $\omega$ 系数为偶数的子群，指数为 $2$。对基 $(1,\sqrt5)$，迹配对矩阵为 $\operatorname{diag}(2,10)$，因为 $T(\sqrt5)=0$、$T(5)=10$，判别式为 $20$。对整基 $(1,\omega)$，迹为 $1$、范数 $-1$，故由 (1.3) 判别式为 $1-4(-1)=5$。这两个判别式的比恰为指数的平方。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**解答 2.1。** 此处 $f(X)=X^2+5$，$\omega=\sqrt{-5}$。模 $2$ 得 $(X-1)^2$，所以 $(2)=\mathfrak p_2^2$，$\mathfrak p_2=(2,1+\omega)$，商为 $\mathbb F_2$。模 $3$ 得 $(X-1)(X+1)$，所以 $(3)=(3,\omega-1)(3,\omega+1)$，每个商均为 $\mathbb F_3$。模 $11$ 的平方剩余为 $0,1,3,4,5,9$，其中无 $-5\equiv6$，所以该二次多项式不可约。$(11)$ 自身为素理想，剩余域有 $11^2$ 个元素。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**解答 2.2。** $\omega=(1+\sqrt5)/2$ 的多项式是 $f(X)=X^2-X-1$。模 $2$ 得 $X^2+X+1$，在 $0,1$ 处都取值 $1$，所以 $2$ 惰性，$(2)$ 的商有 $4$ 个元素。模 $5$ 得 $(X-3)^2$，可取 $r=3$，此时 $f(3)=5$，恰有一个因子 $5$，所以 $(5)=(5,\omega-3)^2$。模 $11$ 时 $4,8$ 是两个根，因为 $f(4)=11,\ f(8)=55$。故 $(11)=(11,\omega-4)(11,\omega-8)$，两个商各有 $11$ 个元素。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**解答 2.3。** 将 $\theta$ 送到 $1\in\mathbb F_2$ 与方程 $\theta^2=5$ 相容，所以 $P$ 是该满同态的核，$A/P\simeq\mathbb F_2$。计算
$$
 (\theta-1)^2=6-2\theta=4-2(\theta-1),
$$
故 $P^2=(4,2(\theta-1),(\theta-1)^2)=(4,2(\theta-1))=2P$。由于 $1\notin P$ 且环为整环，$2\notin2P$，所以 $2P\ne2A$。此处用来代入的多项式是 $X^2-5$，在重根代表 $1$ 的值为 $-4$，被 $2^2$ 整除。从 $4$ 与 $f(1)$ 无法取线性组合得到 $2$。定理 2.1 的整数环整基保证这个障碍不会发生。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**解答 2.4。** 写 $\mathfrak p_2=(2,1+\sqrt{-5})$，$\mathfrak p_{3,+}=(3,\sqrt{-5}-1)$，$\mathfrak p_{3,-}=(3,\sqrt{-5}+1)$。由定理 2.1，
$$
 (6)=(2)(3)=\mathfrak p_2^2\mathfrak p_{3,+}\mathfrak p_{3,-}.
$$
两个 $3$ 上方的理想互素，交等于积 $(3)$。$\mathfrak p_2^2=(2)$ 的指数为 $4$，因为 $O/(2)$ 的每个元素由 $1,\sqrt{-5}$ 两个整基坐标模 $2$ 决定。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**解答 2.5。** $X^2+1$ 模 $5$ 的根是 $2,-2$，因为 $4+1\equiv0$。所以
$$
 (5)=\mathfrak p\mathfrak q,\qquad
 \mathfrak p=(5,i-2),\qquad\mathfrak q=(5,i+2).
$$
$\mathfrak p^{-1}=5^{-1}\mathfrak q$，因为乘上 $\mathfrak p$ 得 $5^{-1}(5)=\mathbb Z[i]$。逆中含有 $(i+2)/5$，其实部 $2/5$ 和虚部 $1/5$ 都不为整数，故不属于高斯整数环。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**解答 3.1。** $N_{K/\mathbb Q}(1+\theta)=1+5=6$，所以其主理想范数为 $6$。模 $\mathfrak p_2=(2,1+\theta)$ 时 $1+\theta$ 为零。模 $\mathfrak p_{3,-}$ 时 $\theta=-1$，所以也为零；模 $\mathfrak p_{3,+}$ 时 $\theta=1$，此值为 $2\ne0$。于是前两个素理想必出现在 $(1+\theta)$ 的素理想分解中，且它们的范数分别是 $2,3$。乘积已经有范数 $6$，所以不能再有其他素因子或提高指数。故 $(1+\theta)=\mathfrak p_2\mathfrak p_{3,-}$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**解答 3.2。** 范数 $1$ 的只有 $O$。若商的阶为素数 $p$，它的加法群由单位元生成，商环是 $\mathbb F_p$，故该理想是 $p$ 上方的素理想。$2$ 上方只有 $\mathfrak p_2$，而 $3$ 上方有 $\mathfrak p_{3,+},\mathfrak p_{3,-}$，这就列全了。因为 $\mathfrak p_2^2=(2)$，$\mathfrak p_2^3=(2)\mathfrak p_2$，范数由乘法性得 $2^3=8$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**解答 3.3。** 两个素理想的范数都是 $3$。若其中一个为主理想，生成元 $a+b\sqrt{-5}$ 应满足 $a^2+5b^2=3$。当 $b$ 非零时左侧至少为 $5$，当 $b=0$ 时 $a^2=3$ 无整数解，所以两者均非主。理想类群只有两个元素，它们因此同属非平凡类。它们的乘积是 $(3)$，即这一个非平凡类的平方为主类。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**解答 3.4。** 整数环的判别式为 $-7$，故每个类含范数至多 $2\sqrt7/\pi<2$ 的整理想。范数只能等于 $1$，所以类群平凡。域范数 $N_{K/\mathbb Q}(\omega)=2$，从主理想范数公式得 $\mathcal N((\omega))=2$。因此商环是 $\mathbb F_2$，证明 $(\omega)$ 为素理想。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**解答 3.5。** 四者都不是单位，其域范数依次为 $4,9,6,6$。如果可分成两个非单位，则两个正整数范数都至少为 $2$。对 $4,9,6$，可能的乘法分解分别要求 $2\cdot2,3\cdot3,2\cdot3$。但方程 $a^2+5b^2=2$ 与 $a^2+5b^2=3$ 都没有整数解。因此四个元素都是不可约元。

有
$$
 6=2\cdot3=(1+\sqrt{-5})(1-\sqrt{-5}).
$$
两组因子的域范数集合分别为 $\{4,9\}$ 与 $\{6,6\}$，所以即使允许交换次序和乘单位，两种分解仍不同。由练习 3.1，$(1+\sqrt{-5})=\mathfrak p_2\mathfrak p_{3,-}$。相同的模根计算给 $(1-\sqrt{-5})=\mathfrak p_2\mathfrak p_{3,+}$，所以两组主理想继续分解，都得到同一个素理想乘积 $\mathfrak p_2^2\mathfrak p_{3,+}\mathfrak p_{3,-}$。

</div>
