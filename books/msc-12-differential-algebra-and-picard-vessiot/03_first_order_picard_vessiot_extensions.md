# 第三章　从对数导数分类一阶 Picard–Vessiot 扩张

方程 $Dy=ay$ 的两个非零解相除，所得元素是常数。因此添入一个非零解以后，仍要检查常数域是否增大。另一个决定性问题是，某个正整数倍的 $a$ 能否已经写成底域元素的对数导数。它决定了解能否代数地添进来，也决定了微分自同构是有限个根单位的缩放，还是任意非零常数的缩放。

## 3.1　整数关系与代数解的次数

沿用[第一章](01_derivations_and_differential_field_extensions.md)的微分域 $(K,D)$，设 $K$ 的特征为零，常数域 $C=C_K$ 代数闭。固定 $a\in K$。对方程
$$
Dy=ay
\tag{3.1}
$$
称微分域扩张 $L/K$ 为一阶 **Picard–Vessiot 扩张**，若 $L=K(y)$，其中 $y\ne0$ 满足 (3.1)，且 $C_L=C$。因 $Dy=ay$，域 $K(y)$ 已经在导子下封闭。任何两个在同一微分域中的非零解之商的导数为零，因为它们的对数导数都等于 $a$。

考虑整数子群
$$
\Gamma_a=\{n\in\mathbb Z: n a=\operatorname{dlog}(f)
                       \text{ 对某个 } f\in K^\times \text{ 成立}\}.
\tag{3.2}
$$
零对应 $f=1$，对数导数的乘法及取逆公式表明它对加法与负号封闭。若它非零，则有最小正元素 $n$。对任意 $m\in\Gamma_a$，作整数带余除法 $m=q n+r$，$q\in\mathbb Z$、$0\le r<n$。封闭性给 $r=m-qn\in\Gamma_a$，最小性使 $r=0$。反过来每个 $qn$ 都在子群中，故 $\Gamma_a=n\mathbb Z$。

**引理 3.1（代数解的次数给一个整数关系）。** 设 $y\ne0$ 在某个微分域扩张中满足 (3.1)，且在 $K$ 上代数。若 $d=[K(y):K]$，则 $d\in\Gamma_a$。

**证明。** 设 $P(T)\in K[T]$ 是 $y$ 的首一最小多项式，次数为 $d$。由 $P(y)=0$ 求导，并用 $Dy=ay$，得到
$$
\bigl(D_{\rm coeff}P+aT P_T\bigr)(y)=0 .
$$
此多项式次数至多为 $d$，它的 $T^d$ 系数是 $d a$。减去 $d aP$ 后次数低于 $d$，且仍在 $y$ 处为零，所以差多项式为零。比较常数项得 $D(P(0))=d aP(0)$。这里 $P(0)\ne0$，因为 $P$ 不可约，若 $P(0)=0$ 则 $P=T$，会有 $y=0$。因此 $d a=\operatorname{dlog}(P(0))$，正是 $d\in\Gamma_a$。$\square$

## 3.2　两种构造及其唯一性

**定理 3.2（一阶 Picard–Vessiot 扩张的分类）。** 在上述假设下，(3.1) 有 Picard–Vessiot 扩张，且唯一到微分 $K$-同构。

- 若 $\Gamma_a=n\mathbb Z$，$n>0$，取满足 $D f=n a f$ 的 $f\in K^\times$。可取 $L=K(y)$，其中 $y^n=f$，且 $[L:K]=n$。
- 若 $\Gamma_a=\{0\}$，可取 $L=K(T)$，其中 $T$ 超越且 $D T=aT$。

**证明。** 首先设 $\Gamma_a=n\mathbb Z$ 且 $n>0$。在代数闭包中取 $T^n-f$ 的一个根 $y$。由于 $f\ne0$，$y\ne0$。由定理 1.3，导子唯一延拓到 $K(y)$。对 $y^n=f$ 求导并在特征零下消去 $n y^{n-1}$，得到 $D y=a y$。由引理 3.1，$y$ 在 $K$ 上的次数 $d$ 满足 $d\in n\mathbb Z$，且 $1\le d\le n$，所以 $d=n$。这也证明了 $T^n-f$ 不可约。$C$ 代数闭与推论 1.4 一起保证 $K(y)$ 不添常数。

若另一个 Picard–Vessiot 扩张由非零解 $z$ 生成，则
$$
D(z^n/f)=0 .
$$
由于它的常数域是 $C$，可写 $z^n/f=c\in C^\times$。用 $C$ 的代数闭性取 $\lambda\in C^\times$ 使 $\lambda^n=c$，则 $z/\lambda$ 仍生成该扩张，且满足 $(z/\lambda)^n=f$。两边的生成元有同一首一最小多项式，所以 $y\mapsto z/\lambda$ 给出域的 $K$-同构。它在生成元和 $K$ 上都保持导子，故为微分同构。

再设 $\Gamma_a=\{0\}$。由定理 1.1，在 $K(T)$ 上可规定 $D T=aT$。为证常数域仍是 $C$，取一个非零常数候选 $P/Q$，其中 $P,Q\in K[T]$ 非零且互素。求导为零给 $D(P)Q=P D(Q)$。从互素性得 $P\mid D(P)$、$Q\mid D(Q)$。这里 $D$ 不提高多项式的次数，因为其作用是系数求导和 $aT$ 乘形式导数之和。因此存在同一个 $b\in K$，使
$$
D(P)=bP,\qquad D(Q)=bQ .
$$
若 $p_i,p_j$ 是 $P$ 的两个非零系数且 $i\ne j$，逐项比较给
$$
D(p_i)/p_i+i a=b,\qquad D(p_j)/p_j+j a=b .
$$
相减得 $(i-j)a=\operatorname{dlog}(p_j/p_i)$，与 $\Gamma_a=\{0\}$ 矛盾。因此 $P$ 只有一项，$Q$ 同理。于是 $P/Q=cT^k$，其中 $c\in K^\times,k\in\mathbb Z$。常数条件这时给
$$
k a=\operatorname{dlog}(c^{-1}) .
$$
所以 $k=0$，且 $D c=0$，从而 $P/Q\in C$。零元素当然也是常数。这就验证了 $C_{K(T)}=C$。

在这第二种情形，任一微分扩张中的非零解若是代数的，由引理 3.1 会给出 $\Gamma_a$ 的正元素，矛盾。因此任一 Picard–Vessiot 扩张的生成解 $z$ 都超越。$T\mapsto z$ 给出域的 $K$-同构，且因 $D T=aT$、$Dz=az$ 而保持导子，故也是微分同构。$\square$

## 3.3　自同构和固定域

记 $G=\operatorname{Aut}_D(L/K)$，即在 $K$ 上为恒等且与 $D$ 交换的域自同构组成的群。写 $\mu_n(C)=\{c\in C^\times:c^n=1\}$。

**定理 3.3（群及固定域）。** 对定理 3.2 的 $L/K$，若 $\Gamma_a=n\mathbb Z$ 且 $n>0$，则 $G\cong\mu_n(C)$。若 $\Gamma_a=\{0\}$，则 $G\cong C^\times$。两种情形都有 $L^G=K$。

**证明。** 若 $\sigma\in G$，则 $\sigma(y)$ 是另一个非零解，所以 $\sigma(y)/y\in C^\times$。$L$ 由 $y$ 生成，因而这个常数决定整个 $\sigma$。所有 $\sigma$ 固定 $C\subseteq K$，所以复合对应常数的乘法。

在有限情形，$y^n=f$ 给出 $\sigma(y)=c y$ 时 $c^n=1$。反过来，对每个这样的 $c$，$c y$ 满足首一最小多项式 $T^n-f$，故 $y\mapsto c y$ 给出 $L$ 的 $K$-自同构，逆由 $c^{-1}$ 给出。它保持导子，因为 $D(c y)=a(c y)$。在超越情形，$T\mapsto cT$ 对任意 $c\in C^\times$ 都给出同样意义下的微分自同构。

计算有限情形的固定域时，用基 $1,y,\ldots,y^{n-1}$。若 $z=\sum_{i=0}^{n-1} b_i y^i$ 被所有 $c\in\mu_n(C)$ 固定，则逐项比较给 $(c^i-1)b_i=0$。特征零和 $C$ 代数闭保证 $T^n-1$ 有 $n$ 个不同的根。对 $0<i<n$，至多 $i$ 个根同时满足 $c^i=1$，故有一个 $c$ 迫使 $b_i=0$。从而 $z=b_0\in K$。若 $n=1$，基只有 $1$，结论仍成立。

在超越情形，若 $P(T)/Q(T)$ 被所有缩放 $T\mapsto cT$ 固定，则每个 $c\in C^\times$ 都满足
$$
P(cT)Q(T)=P(T)Q(cT).
$$
把 $c$ 换成变量 $U$，两边之差是 $K(T)[U]$ 中的多项式，且在无限多个 $c$ 处取零，故是零多项式。令 $Z$ 是另一个独立变量，代入 $U=Z/T$，得 $P(Z)Q(T)=P(T)Q(Z)$。取 $Q(Z)$ 的任一个非零系数 $q_i$。比较 $Z^i$ 的系数得到 $p_iQ(T)=q_iP(T)$，于是 $P(T)/Q(T)=p_i/q_i\in K$。两种情形原本都固定 $K$，所以固定域恰为 $K$。$\square$

## 3.4　在有理函数域中计算两支

取 $K=C(x)$、$D=d/dx$，其中 $C$ 为代数闭特征零域。由第一章，$C$ 正是常数域。

**例题 3.4（超越解）。** 对 $a=1$，任意非零 $f=P/Q\in C(x)$ 的对数导数是 $(P'Q-PQ')/(PQ)$。其分子若非零，次数严格小于分母的次数。它因此无法等于非零的整数常数 $n$。故 $\Gamma_1=\{0\}$，可添一个超越元 $T$ 使 $D T=T$，群为 $C^\times$，固定域为 $C(x)$。

**例题 3.5（有限代数解）。** 对 $a=1/(m x)$，其中 $m\ge2$，取 $f=x$ 可见 $m\in\Gamma_a$。若存在非零 $g\in C(x)$ 使 $\operatorname{dlog}(g)=n/(m x)$，将 $g$ 写成 $x^k u/v$，其中 $k\in\mathbb Z$、$u,v\in C[x]$ 且 $u(0)v(0)\ne0$。于是
$$
\operatorname{dlog}(g)=\frac{k}{x}+\frac{u'}{u}-\frac{v'}{v}.
$$
乘以 $x$ 并在 $x=0$ 求值，得到 $k=n/m$。因此 $n$ 必须为 $m$ 的整数倍，$\Gamma_a=m\mathbb Z$。扩张可取 $y^m=x$，次数及群的阶均为 $m$。如果 $a$ 已是底域某个非零元素的对数导数，则 $n=1$，扩张就是 $K$ 本身。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（把一个已知因子乘进解）。** 对 $b\in K^\times$，置 $\widetilde a=a+\operatorname{dlog}(b)$。证明 $\Gamma_{\widetilde a}=\Gamma_a$。若 $y$ 生成 $D y=a y$ 的 Picard–Vessiot 扩张，给出 $Dz=\widetilde a z$ 的一个生成同一域的非零解。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（由有理系数读出代数次数）。** 在 $C(x)$ 上取 $a=3/(4x)$。利用在 $x=0$ 的幂次算出 $\Gamma_a$，构造一阶扩张并求其群与固定域。若生成解满足 $y^4=x^3$，再给出同一个域中一个满足 $t^4=x$ 的元素。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（有理函数的对数导数不能等于某些多项式）。** 在 $C(x)$ 上取 $a=x$。证明任何正整数倍的 $a$ 都不是有理函数的对数导数。由定理 3.2、3.3 写出相应扩张、群和固定域。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（超越支的一个有限子群）。** 在 $\Gamma_a=\{0\}$ 时令 $L=K(T)$ 如定理 3.2。对整数 $m\ge2$，取由缩放 $T\mapsto cT$（$c^m=1$）组成的子群。证明它的固定域是 $K(T^m)$。先用按次数模 $m$ 分组的方式证明 $1,T,\ldots,T^{m-1}$ 在 $K(T^m)$ 上线性无关。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（常数域非代数闭时的唯一性）。** 取 $K=\mathbb R(x)$、$D x=1$，考察 $D y=y/(2x)$。分别通过 $x=u^2$ 和 $x=-v^2$ 将 $K$ 嵌入 $\mathbb R(u)$ 和 $\mathbb R(v)$。在这两个域中给出延拓后的导子，证明 $u,v$ 分别给出不添常数的解域，再证明这两个域不存在在 $K$ 上为恒等的微分同构。

</div>
