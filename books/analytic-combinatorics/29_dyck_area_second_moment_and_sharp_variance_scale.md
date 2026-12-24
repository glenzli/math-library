# 第二十九章　面积的方差为什么是三次量级，而不是均值的平方根

上一章算出，半长为 $n$ 的均匀 Dyck 路径的平均面积是 $n^{3/2}$ 级别。平均值本身并没有告诉我们每条路径是不是差不多都长成一个样子。为此要在同一条路径上读两次面积标记，而不是把两条独立路径的读数相乘。二阶导数会把「左段内部的面积」与「抬高左段增加的面积」同时记账。它在奇点处多出的极点阶数，给出了方差所在的尺度，甚至足以排除一个通常的高斯极限。

## 29.1　二次标记读的是阶乘矩

沿用[第二十八章](28_dyck_area_carlitz_riordan_polynomials_and_exact_mean.md)的 $\mathcal C(z,q)$、$C(z)$、$s=\sqrt{1-4z}$ 与 $M=\partial_q\mathcal C|_{q=1}$。令
$$
 Q(z)=\left.\partial_q^2\mathcal C(z,q)\right|_{q=1}
       =\sum_{n\ge0}z^n\sum_{P:\,|P|=2n} B(P)(B(P)-1).
$$
二阶导数给的是 $B(B-1)$，而不是 $B^2$。对 (28.3) 求两次导数，第一份 $\mathcal C(qz,q)$ 的两阶读数分别为 $z C'+M$ 与 $z^2 C''+2z M'+Q$，所以
$$
 Q=\frac{z}{s}\left[C\bigl(z^2 C''+2zM'\bigr)+2(zC'+M)M\right].
\tag{29.1}
$$
分母 $s=1-2zC$ 是把右边两份含 $Q$ 的项移到左边所得。这里的 $2zM'$ 正是链式法则记下的交叉项；若把向左段加高度的 $qz$ 固定不动，会丢掉它。

利用 $z=(1-s^2)/4$，$C=2/(1+s)$，以及 $d/dz=-(2/s)d/ds$，右侧是一个关于 $s$ 的有理式，只可能在 $s=0,-1$ 有极点。从 (28.5) 得
$$
 C=2+O(s),\quad C'=O(s^{-1}),\quad C''=O(s^{-3}),\quad
 M=\tfrac12s^{-2}+O(s^{-1}),\quad M'=2s^{-4}+O(s^{-3}).
$$
所以方括号内令发散最快的一项来自 $C\cdot2zM'$，首系数是 $2$；另一项来自 $2M^2$，首系数是 $1/2$。乘 $z/s$ 后，
$$
             Q=\tfrac58 s^{-5}+O(s^{-4}) .
\tag{29.2}
$$

## 29.2　把局部主项变成系数误差

在这里可以不用额外的奇点转移定理。对关于 $s$ 的有理式作分式拆分：若只在 $s=0,-1$ 处有极点，它是有限个 $s^{-a}$、$(1+s)^{-b}$ 及 $s$ 的多项式的线性组合。对整数 $a\ge1$，二项级数给
$$
 [z^n]s^{-a}
    =4^n\frac{\Gamma(n+a/2)}{\Gamma(a/2)\Gamma(n+1)}
    =O(4^n n^{a/2-1}) .
\tag{29.3}
$$
而 $(1+s)^{-b}=2^{-b}C^b$。令 $W=C-1$，则 $W=z(1+W)^2$；由[第八章](08_lagrange_inversion_and_labelled_trees.md)的 Lagrange 反演，
$$
 [z^n] C^b=\frac{b}{2n+b}\binom{2n+b}{n}
          =O(4^n n^{-3/2}) \qquad (b\ge1\text{ 固定}).
\tag{29.4}
$$
对 $s$ 的多项式，偶次幂已是 $z$ 的多项式；奇次幂是 $s$ 乘 $z$ 的多项式，由[第四章](04_transfer_square_root_coefficients.md)或二项级数知其高次系数同样是 $O(4^n n^{-3/2})$。故 (29.2) 中除主项外的系数有共同上界 $O(4^n n)$，不只是形式地写一个 $O(s^{-4})$ 便直接跳到系数结论。

**定理 29.1（面积的二阶常数）。** 半长 $n$ 的均匀 Dyck 路径 $P_n$ 满足
$$
 \frac{\mathbb E A(P_n)^2}{n^3}\longrightarrow\frac{10}{3},
 \qquad
 \frac{\operatorname{Var}(A(P_n))}{n^3}\longrightarrow\frac{10}{3}-\pi .
\tag{29.5}
$$

**证明。** 将 (29.3) 在 $a=5$ 处用 Stirling 公式取首项，$\Gamma(5/2)=3\sqrt\pi/4$。于是
$$
 [z^n] Q=\frac{5}{6\sqrt\pi}4^n n^{3/2}+O(4^n n).
$$
除以 $C_n(1)\sim4^n/(\sqrt\pi\,n^{3/2})$ 得 $\mathbb E[B(B-1)]\sim(5/6)n^3$。$\mathbb EB$ 只有 $n^{3/2}$ 阶，且 $n\mathbb EB=O(n^{5/2})$，所以 $\mathbb E(2B+n)^2$ 的首项来自 $4\mathbb E[B(B-1)]$。减去 (28.6) 的均值平方，便得到方差系数。$\square$

## 29.3　同一个计算还能验证非退化性

为了从两矩推出对子列极限的结论，还应防止平方矩由极少数面积特别大的路径承担。令 $R=\partial_q^3\mathcal C(z,q)|_{q=1}$，同样由乘积法则得
$$
 \begin{aligned}
 R=\frac{z}{s}\big[&
 C(z^3 C'''+3z^2 M''+3zQ')\\
 &+3(z^2 C''+2zM'+Q)M+3(zC'+M)Q\big].
 \end{aligned}
\tag{29.6}
$$
对 $z$ 求一次导数至多让 $s=0$ 的极点阶数增加二。$C$ 在 $s=0$ 解析，所以 $C'''=O(s^{-5})$。由已知 $M$ 与 $Q$ 的极点阶数，括号内至多七阶，故 $R=O(s^{-8})$。它仍是同一类仅有 $s=0,-1$ 两处潜在极点的有理式。上面的分式拆分和 (29.3)–(29.4) 给 $[z^n]R=O(4^n n^3)$，除以 Catalan 数后，$\mathbb E[B(B-1)(B-2)]=O(n^{9/2})$。加回较低阶矩就得
$$
 \sup_{n\ge1}\mathbb E\left(\frac{A(P_n)}{n^{3/2}}\right)^3<\infty .
\tag{29.7}
$$
令 $X_n=A(P_n)/n^{3/2}$。非负性与矩界给紧性，且 $\mathbb E[X_n^2\mathbf 1_{\{X_n>t\}}]\le\mathbb E[X_n^3]/t$，故平方一致可积。任一弱收敛子列的极限都继承均值 $\sqrt\pi$ 与方差 $10/3-\pi>0$，同时支撑在非负半轴。它不能是非退化 Gaussian；中心化后只是把这个半轴平移，仍然不能。这个结论没有识别唯一的极限分布；要认出完整的面积律，需要另证更高矩的确定性或路径级收敛。

## 习题

<div data-mb-exercise="ch29-ex01">

用 $C_3(q)=1+2q+q^2+q^3$ 精确计算 $\mathbb E[B(B-1)]$ 和 $\operatorname{Var}(A)$，并明确在什么地方须把阶乘矩换回普通二阶矩。

</div>

<div data-mb-exercise="ch29-ex02">

分别给出 $[z^n]s^{-4}$ 和 $[z^n](1+s)^{-2}$ 的精确式，再说明 $[z^n]s^3$ 为什么是 $O(4^n n^{-3/2})$。用以核对三类余项不会影响 $s^{-5}$ 的主项。

</div>

<div data-mb-exercise="ch29-ex03">

令 $\mu_n=\mathbb EA(P_n)$。用 Cauchy–Schwarz 和本章的二阶矩，证明 $\Pr(A(P_n)\ge\mu_n/2)$ 的下极限至少是 $3\pi/40$。

</div>

<div data-mb-exercise="ch29-ex04">

在 (29.6) 中只追踪 $s^{-7}$ 的括号项，求 $R$ 的 $s^{-8}$ 系数。由此求 $\mathbb E[B(B-1)(B-2)]/n^{9/2}$ 的极限。

</div>

<div data-mb-exercise="ch29-ex05">

设 $Z_n$ 为面积减去精确均值再除以精确标准差（对方差非零的 $n$）。不用知道完整极限律，给出一个有限的统一渐近下界，说明 $Z_n$ 不可能收敛到标准正态。

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
