# 第七十七章 q-Gamma 函数的对数凸唯一性与 Jackson Beta 积分

上一章的 $q$-Pochhammer 积与普通升阶乘之间存在明确的极限对应。现在将这些乘积用于变形阶乘函数，构造同时保持正值、对数凸性和一步递推的 $q$-Gamma 函数。这一构造可由类似于经典 Bohr–Mollerup 定理的夹逼方法唯一确定，并且能严格控制 $q$ 趋于一时的极限。最后引入几何网格上的 Jackson 积分，将上一章的无限 $q$-二项式定理转化为精确的 $q$-Beta 积分公式。

## 77.1 q-Gamma 的定义与递推

固定 $0<q<1$ 与 $x>0$。记 $[x]_q=(1-q^x)/(1-q)$，定义

$$
\Gamma_q(x)=(1-q)^{1-x}\frac{(q;q)_\infty}{(q^x;q)_\infty}.
$$

两乘积均严格正。利用 $(q^x;q)_\infty=(1-q^x)(q^{x+1};q)_\infty$ 得

$$
\Gamma_q(1)=1,\qquad \Gamma_q(x+1)=[x]_q\Gamma_q(x).
$$

特别对于整数 $n\ge1$，$\Gamma_q(n)=\prod_{j=1}^{n-1}[j]_q$。这就是通常阶乘关系的 $q$ 变形。

对实 $x>0$，$\log\Gamma_q(x)$ 除了仿射项与常数，其非仿射部分为 $-\sum_{j\ge0}\log(1-q^{x+j})$。在任意紧正区间上，相关级数及其前两次微分一致收敛（分母同样有正下界，分子按 $q^j$ 衰减），因此

$$
\frac{d^2}{dx^2}\log\Gamma_q(x)
=(\log q)^2\sum_{j=0}^\infty\frac{q^{x+j}}{(1-q^{x+j})^2}>0.
$$

这证明严格对数凸性。此处只在正实轴上讨论函数值和实微分，并不预设复参数延拓的性质。

## 77.2 q 版 Bohr–Mollerup 夹逼与唯一性

设 $F:(0,\infty)\to(0,\infty)$ 满足 $F(1)=1$、$F(x+1)=[x]_qF(x)$ 且 $\log F$ 凸。对于 $0<x\le1$ 和整数 $n\ge2$，凸函数割线斜率的单调性给

$$
\log F(n)+x\log[n-1]_q\le\log F(n+x)
\le\log F(n)+x\log[n]_q.
$$

因为左侧的斜率取自 $[n-1,n]$，右侧取自 $[n,n+1]$。另一方面递推给

$$
F(n)=\prod_{j=1}^{n-1}[j]_q,\qquad F(n+x)=F(x)\prod_{j=0}^{n-1}[x+j]_q.
$$

所以任意满足条件的函数都落入同一个夹逼区间

$$
L_{n,q}(x)=\frac{[n-1]_q^x\prod_{j=1}^{n-1}[j]_q}{\prod_{j=0}^{n-1}[x+j]_q}
\le F(x)\le
\frac{[n]_q^x\prod_{j=1}^{n-1}[j]_q}{\prod_{j=0}^{n-1}[x+j]_q}=U_{n,q}(x).
$$

当固定 $q$、$n\to\infty$，两端比值 $U_{n,q}/L_{n,q}=([n]_q/[n-1]_q)^x\to1$，因为两方括号都趋于 $(1-q)^{-1}$。既然上节构造的 $\Gamma_q$ 已满足三条件，则 $F(x)/\Gamma_q(x)$ 被同样趋于一的上下比值夹住，故相等。再用递推推广至全部 $x>0$。这证明 $q$-Gamma 的唯一性；不需要单独假设可微或连续（凸性的要求本身足够）。

## 77.3 q 趋于一的一致经典极限

固定 $x\in(0,1]$、$n\ge2$，每个有限方括号 $[s]_q\to s$ 当 $q\uparrow1$，所以夹逼区间 $L_{n,q}(x),U_{n,q}(x)$ 分别趋于普通 Gamma 函数的对应夹逼界 $L_n(x),U_n(x)$，即把方括号替换为其内部实数。经典 $\Gamma(x)$ 也在该区间内（同样由正值、递推及对数凸性）。而 $U_n/L_n=(n/(n-1))^x\to1$。先使 $n$ 足够大，再使 $q$ 足够接近一，可得

$$
\Gamma_q(x)\longrightarrow\Gamma(x).
$$

此外这个收敛在 $x>0$ 的任意紧区间上一致。由递推式可以将逐点收敛推广至全正轴。为了获得局部一致性，使用如下凸性事实：有限凸函数在开区间上逐点趋于有限凸函数，则在每个内紧区间上一致收敛。其原因是内紧区间的斜率由两侧固定外点的函数值差统一控制，因而等度连续，再用有限网升级逐点收敛。前面已经由固定 $x\in(0,1]$ 及递推得到全正轴逐点收敛，对 $\log\Gamma_q$ 使用这个事实即可获得任意紧正区间的一致收敛，并由指数连续性得到对应 $\Gamma_q$ 的结论。

## 77.4 Jackson 积分与 q-Beta

定义 Jackson 积分（几何网格的加权求和）为

$$
\int_0^1 g(t)\,d_qt=(1-q)\sum_{k=0}^\infty q^k g(q^k),
$$

在绝对收敛时使用，对非负函数也可取扩展值。若 $x>0$、$y>0$，定义实阶 $q$-Pochhammer 的比值 $(a;q)_s=(a;q)_\infty/(a q^s;q)_\infty$，只在分母非零时使用它。此处 $a=qt$ 且 $t=q^k$，所以 $a q^{y-1}=q^{k+y}<1$，分母严格正。于是 $q$-Beta 积分

$$
B_q(x,y)=\int_0^1 t^{x-1}(qt;q)_{y-1}\,d_qt
$$

的级数中各项非负。代入乘积的移位关系，

$$
(q^{k+1};q)_{y-1}
=\frac{(q;q)_\infty}{(q^y;q)_\infty}\frac{(q^y;q)_k}{(q;q)_k}.
$$

因此通过第76章的无限 $q$-二项式定理（参数 $a=q^y,z=q^x$，故 $|z|<1$），

$$
\begin{aligned}
B_q(x,y)&=(1-q)\frac{(q;q)_\infty}{(q^y;q)_\infty}
\sum_{k=0}^\infty\frac{(q^y;q)_k}{(q;q)_k}q^{kx}\\
&=(1-q)\frac{(q;q)_\infty(q^{x+y};q)_\infty}{(q^x;q)_\infty(q^y;q)_\infty}\\
&=\boxed{\frac{\Gamma_q(x)\Gamma_q(y)}{\Gamma_q(x+y)}}.
\end{aligned}
$$

所以级数有限，并且在 $x,y>0$ 时 $B_q(x,y)=B_q(y,x)$。最后由 $q$-Gamma 的经典极限得到 $B_q(x,y)\to B(x,y)$，在 $x,y$ 的紧正区域上一致。这避免直接在几何网格接近连续积分并带端点奇性的情况下，未经控制地交换乘积和积分极限。

## 77.5 习题

<div data-mb-exercise="ch77-ex01">

由无限乘积定义证明 $\Gamma_q(n)=\prod_{j=1}^{n-1}[j]_q$，并计算其对数二阶导数，给出逐项微分的控制依据。

</div>

<div data-mb-exercise="ch77-ex02">

对 $0<x\le1$ 推导夹逼上下界，并证明任意两个满足归一化、递推及对数凸条件的正函数相等。

</div>

<div data-mb-exercise="ch77-ex03">

从夹逼固定 $n$ 的经典极限证明逐点 $\Gamma_q\to\Gamma$。再说明正轴内紧区间上如何利用凸性获得一致收敛。

</div>

<div data-mb-exercise="ch77-ex04">

直接计算 Jackson Beta 积分 $B_q(x,1)$ 与 $B_q(x,2)$，并与 Gamma 比值公式核对。

</div>

<div data-mb-exercise="ch77-ex05">

从 Gamma 比值推导 q-Beta 递推关系 $B_q(x+1,y)=[x]_q B_q(x,y)/[x+y]_q$ 及其交换参数版本，并验证 $q\uparrow1$ 后恢复经典关系。

</div>

[本章习题解答](SOLUTIONS.md#第七十七章)
