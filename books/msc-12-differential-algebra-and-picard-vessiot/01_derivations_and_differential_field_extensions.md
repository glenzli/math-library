# 第一章　微分域、导子延拓与常数

从有理函数域添进一个满足 $y^2=x$ 的根后，导数也要与这条平方关系相容。对两边求导就得 $2y\,Dy=1$，于是新元素的导数已经受到原关系限制。要把这种计算当成域上的运算，还须验证它与多项式代表及有理表达式的选取无关。常数域的变化也需要另行检查。

## 1.1　导子决定哪些等式

本书的域都是交换域，特征为零。域 $K$ 上的**导子**是加法映射 $D:K\to K$，满足
$$
D(ab)=D(a)b+aD(b) \qquad(a,b\in K).
\tag{1.1}
$$
带这样的 $D$ 的域称为**微分域**。若 $E$ 含 $K$，且 $E$ 的导子限制在 $K$ 上是指定的 $D$，则称 $E/K$ 为微分域扩张。微分域同态是与导子交换的有幺域同态。

由 $D(1\cdot1)=2D(1)$ 得 $D1=0$。当 $a\ne0$，对 $aa^{-1}=1$ 用 (1.1)，得到
$$
D(a^{-1})=-a^{-2}D a,\qquad
D(a/b)=\frac{b D a-a D b}{b^2}\quad(b\ne0).
\tag{1.2}
$$
全体导数为零的元素组成 $K$ 的一个子域，称为**常数域**，记 $C_K=\ker D$。它包含素域 $\mathbb Q$。对非零元素 $u$ 定义对数导数 $\operatorname{dlog}(u)=D u/u$。乘积公式给出
$$
\operatorname{dlog}(uv)=\operatorname{dlog}(u)+\operatorname{dlog}(v),
\qquad
\operatorname{dlog}(u^{-1})=-\operatorname{dlog}(u).
\tag{1.3}
$$
因此它是从 $K^\times$ 到 $K$ 加法群的同态，其核为 $C_K^\times$。

## 1.2　先在多项式上指定新变量的导数

令 $T$ 在 $K$ 上超越。对 $P(T)=\sum_i p_iT^i$ 定义 $D_{\rm coeff}P=\sum_i D(p_i)T^i$，并用 $P_T$ 表示对变量 $T$ 的形式导数。这两个运算处理的是不同的因子。

**定理 1.1（有理函数上的延拓）。** 给定 $h(T)\in K[T]$，导子 $D$ 唯一延拓到 $K(T)$ 且满足 $D T=h(T)$。对多项式 $P$，延拓后的导数为
$$
D P=D_{\rm coeff}P+h(T)P_T.
\tag{1.4}
$$

**证明。** 乘积律逐次给出 $D(T^i)=iT^{i-1}D T$，所以任何延拓都必须满足 (1.4)。反过来，系数导数与形式导数在 $K[T]$ 各自满足乘积律。在交换环中，乘上固定的 $h(T)$ 后仍满足乘积律，所以两者之和确是 $K[T]$ 的导子。暂记它为 $\Delta$。

对 $P/Q$ 且 $Q\ne0$，按 (1.2) 定义导数候选值 $(Q\Delta P-P\Delta Q)/Q^2$。若 $P/Q=U/V\ne0$，由 $PV=UQ$ 的乘积律且在 $K(T)$ 中除以这个非零乘积，得到
$$
\frac{\Delta P}{P}+\frac{\Delta V}{V}
 =\frac{\Delta U}{U}+\frac{\Delta Q}{Q}.
$$
两边重新排列并同乘 $P/Q=U/V$，给出两个候选值相等。若分式为零，分子均为零，候选值也为零。

对加法，将 $P/Q+U/V$ 写成 $(PV+UQ)/(QV)$，用乘积律展开，候选值正是
$$
\frac{Q\Delta P-P\Delta Q}{Q^2}+\frac{V\Delta U-U\Delta V}{V^2}.
$$
对乘法，两个非零分式的候选值各可写成原分式乘以 $\Delta P/P-\Delta Q/Q$ 或 $\Delta U/U-\Delta V/V$。乘积分式 $PU/(QV)$ 的相应括号由乘积律相加，故满足 (1.1)。若其中一个分式为零，其候选导数也为零，乘积律同样成立。于是得到导子，且 (1.2) 已确定其在每个分式上的值，证明了唯一性。$\square$

**例题 1.2（通常有理函数的常数）。** 设 $k$ 为特征零域，取其零导子，并在 $k(x)$ 规定 $D x=1$。若非零 $P/Q\in k(x)$ 的导数为零，可取互素的 $P,Q\in k[x]$。由 $P'Q=P Q'$ 得 $P\mid P'$、$Q\mid Q'$，其中撇号是通常的形式导数。非恒定多项式的导数次数小于它的次数且不为零，所以 $P,Q$ 都是常数。加上零元素，可得 $C_{k(x)}=k$。

## 1.3　代数关系确定导数

**定理 1.3（特征零代数扩张的导子）。** 若 $L/K$ 为代数扩张，则 $D$ 唯一延拓到 $L$。设 $\alpha\in L$ 的首一最小多项式为 $m(T)\in K[T]$，则延拓必满足
$$
D\alpha=-\frac{(D_{\rm coeff}m)(\alpha)}{m_T(\alpha)}.
\tag{1.5}
$$

**证明。** 首先 $m_T$ 非零，因为 $m$ 的首项次数是正整数，而 $K$ 的特征为零。又因 $\deg m_T<\deg m$，由最小多项式性质，$m_T(\alpha)\ne0$。对 $m(\alpha)=0$ 使用乘积律，得到
$$
0=(D_{\rm coeff}m)(\alpha)+m_T(\alpha)D\alpha,
$$
这给出 (1.5)。

为构造在 $K(\alpha)$ 上的延拓，记 (1.5) 的右边为 $b$，并对 $P\in K[T]$ 置
$$
\delta(P)=(D_{\rm coeff}P)(\alpha)+P_T(\alpha)b .
$$
这个映射可加，满足 $\delta(PQ)=\delta(P)Q(\alpha)+P(\alpha)\delta(Q)$。由 $\delta(m)=0$、$m(\alpha)=0$，所有 $m$ 的倍式都被送到零，故 $\delta$ 通过 $K[T]/(m)=K(\alpha)$ 成为导子。它延拓 $D$，并且 $\delta(T)=b$。

对一般代数扩张，用 (1.5) 分别指定每个元素的导数。若要比较 $x,y$ 的导数与它们的和及积，可先从 $K$ 延拓到 $K(x)$，再延拓到 $K(x,y)$。上面已证明公式必须成立，所以这个局部延拓在各个元素上都取指定的值。加法及乘积律也由这些局部延拓成立。任一全域延拓都必须取这些值，故唯一。$\square$

**推论 1.4（代数扩张的常数）。** 若 $L/K$ 为代数微分域扩张，则 $C_L$ 中的每个元素都在 $C_K$ 上代数。特别地，若 $C_K$ 已代数闭，则 $C_L=C_K$。

**证明。** 取 $\gamma\in C_L$，以 $m$ 记它在 $K$ 上的首一最小多项式。把 $D\gamma=0$ 代入 $D(m(\gamma))=0$，得到 $(D_{\rm coeff}m)(\gamma)=0$。首一项的系数 $1$ 导数为零，所以 $D_{\rm coeff}m$ 的次数小于 $\deg m$，它必须为零多项式。因此 $m$ 的全部系数属于 $C_K$，而 $\gamma$ 是其中一个根。$C_K$ 代数闭时，这些根都在 $C_K$ 内。$\square$

例如在复有理函数域中加入一个平方为 $x$ 的根 $u$，由 $u^2=x$ 得 $Du=1/(2u)$。虽然可以多表示一些含 $u$ 的函数，常数仍只有 $\mathbb C$。下一章的解空间将以实际常数域为标量域。见[第二章](02_wronskians_and_linear_differential_equations.md)。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1（整数幂的对数导数）。** 对 $a\in K^\times$ 和 $m\in\mathbb Z$，证明 $D(a^m)=m a^{m-1}Da$，并推出 $\operatorname{dlog}(a^m)=m\operatorname{dlog}(a)$。分别说明 $m=0$ 和 $m<0$ 怎么处理。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2（从有理函数的幂次读出对数导数）。** 在带 $d/dx$ 的 $k(x)$ 中，取不同的 $c,d\in k$ 和正整数 $m,n$。计算 $f=(x-c)^m/(x-d)^n$ 的对数导数，并求 $(x-c)\operatorname{dlog}(f)$ 在 $x=c$ 处和 $(x-d)\operatorname{dlog}(f)$ 在 $x=d$ 处的值。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3（两个变量有不同的导数）。** 在 $k(x)$ 上规定 $D x=1$，再添超越元 $T$ 并指定 $D T=T$。由定理 1.1 求 $D\bigl((T+x)/(T-x)\bigr)$。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4（从平方关系得到另一条方程）。** 设 $D x=1$ 且 $u^2=x^2+1$，$u$ 位于某个代数微分域扩张中。求 $Du$，并证明 $x+u$ 非零且 $\operatorname{dlog}(x+u)=1/u$。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5（代数扩张也可能增添常数）。** 对 $K=\mathbb R(x)$、$L=\mathbb C(x)$ 取 $d/dx$。证明 $L/K$ 是二次代数扩张，指出两边的常数域，并说明新常数 $i$ 如何满足推论 1.4 的结论。

</div>
