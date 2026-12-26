# 习题解答

## 第一章　从指数半群到锥中的格点

<div data-mb-solution="atn-relative-lattice-answer" data-mb-for="atn-relative-lattice">

**解答 1.1。** 两生成元的差为 $(0,2)$，且两者都是偶坐标，故 $M=2\mathbb Z^2$。实组合写成 $(2\alpha+2\beta,2\beta)$，其中 $\alpha,\beta\geq0$，所以 $C=\{(r,s):r\geq s\geq0\}$。在 $C\cap M$ 中，系数 $\beta=s/2,\ \alpha=(r-s)/2$ 都是非负整数，故 $\overline S=C\cap M=S$。$(1,1)$ 虽然属于 $C$，却不属于 $M$，而饱和只从 $M$ 中取点。

</div>

<div data-mb-solution="atn-shrink-support-answer" data-mb-for="atn-shrink-support">

**解答 1.2。** 对关系的两个正系数，比分别为 $(1/4)/3=1/12$ 与 $(1/2)/2=1/4$。故取最小值 $1/12$，在原系数中减去 $(1/12)(3,2,-6)$，得到 $(0,1/3,1)$。于是

$$
m=\tfrac13a_2+a_3,\qquad 3m=a_2+3a_3\in S.
$$

$3a_3-a_1-a_2=(1,0)$ 属于 $M$，而 $a_3-(1,0)=(0,1)$，故 $M=\mathbb Z^2$，其中包含 $m$。若要在 $S$ 中得到第一坐标 $1$，必须恰好用一次 $a_3$，且不用 $a_1$。第二坐标因而只能是 $1$ 加上 $3$ 的非负整数倍，不能取 $2$。所以 $m$ 是 $S$ 的一个缺口。

</div>

<div data-mb-solution="atn-lineality-answer" data-mb-for="atn-lineality">

**解答 1.3。** 四个生成元的两个坐标同奇偶，所以 $M$ 中的 $(r,s)$ 满足 $r-s$ 为偶数。反过来，对这种整数点，

$$
(r,s)=s(1,1)+\tfrac{r-s}{2}(2,0)
$$

是整数表示，故 $M=\{(r,s)\in\mathbb Z^2:r\equiv s\pmod2\}$。两条相反的水平方向生成整条横轴，再加 $(0,2)$ 生成上半平面。所有生成元第二坐标都非负，所以 $C=\{(r,s):s\geq0\}$。当 $(r,s)\in C\cap M$，上式中第一项的系数 $s$ 已非负。若第二项系数为负，换用 $(-2,0)$ 及相反的非负系数，便得到 $S$ 中的表示。故 $S=C\cap M$，已饱和。

</div>

<div data-mb-solution="atn-rectangular-residues-answer" data-mb-for="atn-rectangular-residues">

**解答 1.4。** 记三个生成元为 $a_1,a_2,a_3$。由 $3a_3-a_1-a_2=(0,1)$ 和 $a_3-(0,1)=(1,0)$ 得 $M=\mathbb Z^2$。$a_1,a_2$ 生成整个第一象限，$a_3$ 也在其中，所以 $C=\mathbb R_{\geq0}^2$。半开平行四边形是 $[0,3)\times[0,2)$，六个格点是

$$
(0,0),(1,0),(2,0),(0,1),(1,1),(2,1).
$$

所有非负整数点的第一坐标模 $3$、第二坐标模 $2$ 各有唯一的非负余数，因此每个点唯一属于一个 $b+T$，并集就是 $\overline S$。把 $T$ 换成 $S$ 后，$(1,1)$ 同时在 $(0,0)+S$ 和 $(1,1)+S$ 中，所以这些平移会重合。

</div>

<div data-mb-solution="atn-tilted-sector-answer" data-mb-for="atn-tilted-sector">

**解答 1.5。** 四个生成元都满足 $r\geq0$、$0\leq s\leq3r$。反过来，对这样的实点，

$$
(r,s)=(r-s/3)(1,0)+(s/3)(1,3)
$$

是非负表示，故这些不等式确定 $C$。对整数点，把 $s$ 写成 $3q+j$，其中 $q\geq0$、$j\in\{0,1,2\}$。若 $j=0$，取 $q$ 次 $(1,3)$ 与 $r-q$ 次 $(1,0)$。若 $j=1$ 或 $2$，由 $3q+j\leq3r$ 得 $q\leq r-1$，取 $q$ 次 $(1,3)$、一次 $(1,j)$ 与 $r-q-1$ 次 $(1,0)$。均为所需表示。前两个生成元的差是 $(0,1)$，所以生成格为 $\mathbb Z^2$，这也证明该半群饱和。

</div>

## 第二章　正规化如何补齐单项式

<div data-mb-solution="atn-integral-outside-field-answer" data-mb-for="atn-integral-outside-field">

**解答 2.1。** 两个单项式的指数生成 $M=2\mathbb Z^2$，原半群已等于第一象限中的 $M$ 格点，故 $A$ 已整闭。其分式域为 $k(x^2,y^2)$。因为 $(xy)^2=x^2y^2$，$xy$ 满足首一多项式 $T^2-x^2y^2$。若 $xy$ 在 $k(x^2,y^2)$ 中，可写出

$$
xy\,Q(x^2,y^2)=P(x^2,y^2),\qquad Q(x^2,y^2)\ne0 ,
$$

其中 $P,Q$ 为多项式。左边每个非零项的两个指数都奇，右边每个非零项的两个指数都偶。由单项式的线性独立性，这样的等式不成立。故 $xy$ 不属于指定分式域。

</div>

<div data-mb-solution="atn-weight-cancellation-answer" data-mb-for="atn-weight-cancellation">

**解答 2.2。** $x=x^3/x^2$，进而 $y=(xy)/x$，所以都在分式域中。两个给定和式的乘积为 $x^{-2}-y^2$，最小第一坐标权重为 $-2$，因为 $x^{-2}$ 的系数为 $1$。$A$ 的生成元第一指数都非负，而 $x^{-1}+y$ 的最小权重是 $-1$，所以依定理 2.3 证明中的首一式权重比较，它不对 $A$ 整。另一方面，$x+y$ 满足首一式 $T^2-(x^2+2xy+y^2)$，常数项在 $A$ 中，故它对 $A$ 整。这一判断也适用于特征二。

</div>

<div data-mb-solution="atn-residue-module-answer" data-mb-for="atn-residue-module">

**解答 2.3。** 习题 1.4 的格和锥分别是 $\mathbb Z^2$ 和第一象限，因此正规化是 $B=k[x,y]$。其中 $y=(xy)^3/(x^3y^2)$、$x=(xy)/y$，确实都在 $A$ 的分式域。六个余项对应

$$
1,\ x,\ x^2,\ y,\ xy,\ x^2y.
$$

将指数按第一坐标模 $3$、第二坐标模 $2$ 分组，每个单项式唯一表示成其中一个余项乘 $k[x^3,y^2]$ 中的一个单项式。由不交性，若将六个余项各乘上一个 $k[x^3,y^2]$ 的系数后相加为零，所有六个系数都必须为零。因此给出 $k[x^3,y^2]$-模的一组基。由于 $k[x^3,y^2]\subseteq A\subseteq B$，同一组元素也生成整个 $A$-模 $B$。

</div>

<div data-mb-solution="atn-tilted-weight-answer" data-mb-for="atn-tilted-weight">

**解答 2.4。** $y=(xy)/x$，所以三个元素都在分式域中。对指数 $(r,s)$，习题 1.5 的锥可用 $s\geq0$ 和 $3r-s\geq0$ 描述，两式已蕴含 $r\geq0$。权重 $3r-s$ 在 $1+xy^4$ 的两项上分别取 $0,-1$，最小权重为负，故该分式不对 $A$ 整。权重 $s$ 在 $y^{-1}$ 上为 $-1$，故它也不对 $A$ 整。$x^2y^5$ 的指数 $(2,5)$ 满足两个不等式，而且 $x^2y^5=(xy^2)(xy^3)\in A$，所以它对 $A$ 整。

</div>

<div data-mb-solution="atn-finite-holes-conductor-answer" data-mb-for="atn-finite-holes-conductor">

**解答 2.5。** 由例题 2.5，$B=A+Ay$。因此 $bB\subseteq A$ 当且仅当 $b\in A$ 且 $by\in A$。第一个条件排除 $b$ 中的 $y,xy$ 项。第二个条件要求 $by$ 中同样两项的系数为零，而它们分别来自 $b$ 的 $1,x$ 项。所以四个单项式 $1,x,y,xy$ 的系数必须全部为零，其余单项式均可出现。其余单项式恰是可被 $x^2$ 或 $y^2$ 整除的单项式。因此

$$
\mathfrak c=(x^2,y^2)B.
$$

这也直接验证了生成元乘上任意多项式都留在 $A$ 中。

</div>
