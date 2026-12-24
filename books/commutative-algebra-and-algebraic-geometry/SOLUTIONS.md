# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 的解答**　方程 $y=0$ 与 $x(x-1)=0$ 的公共零点恰为 $X$：在域中积为零必有一个因子为零，且 $0\ne 1$。

任取 $f\in k[x,y]$，写成 $f(x,y)=yh(x,y)+p(x)$，其中 $p(x)=f(x,0)$。这是因为 $f$ 中含有正次幂 $y$ 的项都能提出因子 $y$。再作一元带余除法，写成
$$
p(x)=x(x-1)q(x)+r_0+r_1x,\qquad r_0,r_1\in k.
$$
若 $f$ 在 $X$ 上取零，则在 $(0,0)$ 处取值得到 $r_0=0$，在 $(1,0)$ 处取值得到 $r_0+r_1=0$。所以余式为零，$f\in(y,x(x-1))$。反过来，两个生成元在两点都取零，其理想中的每个多项式也如此。故 $I(X)=(y,x(x-1))$。

映射 $[f]\mapsto(f(0,0),f(1,0))$ 良定义，因为代表元相差 $I(X)$ 的元素时，两处的值都不变。若两组值相同，两个代表元的差就在 $I(X)$ 中，所以映射是单射。给定任意 $(u,v)\in k\times k$，多项式 $u+(v-u)x$ 在两点分别取值 $u,v$，故映射是满射。逐点代入保持加法、乘法和单位元，所以这是所求的环同构。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 的解答**　一个多项式在 $X\cup Y$ 上处处取零，恰好是它在 $X$ 上处处取零并且在 $Y$ 上处处取零。这给出 $I(X\cup Y)=I(X)\cap I(Y)$。

由于 $J,K$ 都包含在 $J+K$ 中，在 $J+K$ 的所有多项式上取零的点必属于 $V(J)\cap V(K)$。反过来，若 $a\in V(J)\cap V(K)$，则任意 $f\in J$、$g\in K$ 都满足 $(f+g)(a)=f(a)+g(a)=0$，所以 $a\in V(J+K)$。

对任意 $f\in J$、$g\in K$，乘积 $fg$ 同时属于 $J$ 和 $K$。因此 $JK\subseteq J\cap K$。由包含反转得到
$$
V(J)\cup V(K)\subseteq V(J\cap K)\subseteq V(JK).
$$
若 $a\notin V(J)\cup V(K)$，便可以分别选到 $f\in J$、$g\in K$，使 $f(a)\ne 0$、$g(a)\ne 0$。域中两个非零元素的积非零，故 $(fg)(a)\ne 0$；而 $fg\in JK$，所以 $a\notin V(JK)$。这给出了反向包含，三个集合因而相等。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 的解答**　若 $X$ 有限，令 $p(t)=\prod_{a\in X}(t-a)$，约定空乘积为 $1$。当 $X$ 非空时，由域中积为零的条件，$p$ 的零点恰为 $X$；当 $X$ 为空时，$1$ 也确实没有零点。故有限的 $X$ 本身就是仿射零点集合，从而 $V(I(X))=X$。

若 $X$ 无限，任何在 $X$ 上处处取零的多项式都有无穷多个根，只能是零多项式。因此 $I(X)=(0)$，从而 $V(I(X))=k$。综上，$k$ 的仿射零点集合恰是有限子集和 $k$ 本身；当 $k$ 有限时，所有子集都在第一类中。取 $k=\mathbb R$、$X=\mathbb Z$，就有 $V(I(X))=\mathbb R\supsetneq X$。

在任意维数下，由 $X\subseteq V(I(X))$ 及包含反转可得 $I(V(I(X)))\subseteq I(X)$。另一方面，在 $S\subseteq I(V(S))$ 中取 $S=I(X)$，便得到 $I(X)\subseteq I(V(I(X)))$。两边相等。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 的解答**　实数的平方非负，故 $a^2+b^2=0$ 当且仅当 $a=b=0$。所以 $V(J)=\{(0,0)\}$。多项式在原点取零恰好是常数项为零，而每个非常数单项式都能被 $x$ 或 $y$ 整除。因此 $I(V(J))=(x,y)$。

要证明包含严格，考察其中的 $x$。在复数对 $(1,i)$ 处，$x^2+y^2$ 的值为 $1+i^2=0$，所以 $J$ 的每个元素在这里都取零。但是对任意整数 $m\ge 1$，$x^m$ 在这里的值是 $1$，因而 $x^m\notin J$。这说明 $x\notin\sqrt J$，而 $x\in I(V(J))$。这里的复数代入只用来排除理想成员，并未改变 $V(J)$ 只取实点的约定。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 的解答**　由无限域上的抛物线计算，$I(P)=(y-x^2)$。若 $f$ 在 $L$ 上消失，则 $f(x,0)$ 在 $k$ 的每个元素处取零。因为 $k$ 无限，$f(x,0)$ 是零多项式，而 $f(x,y)-f(x,0)$ 是 $y$ 的倍式。因此 $f\in(y)$；反过来，$y$ 的倍式在 $L$ 上都取零，故 $I(L)=(y)$。于是
$$
I(P)+I(L)=(y-x^2,y)=(y,x^2).
$$
最后一个等号来自 $x^2=y-(y-x^2)$ 及 $y-x^2\in(y,x^2)$。

曲线与直线的交点满足 $y=0$ 和 $x^2=0$，故只有原点。多项式在原点取零等价于没有常数项，所以 $I(P\cap L)=(x,y)$。理想 $(y,x^2)$ 和 $(x,y)$ 的零点集合都是原点，但它们不是同一个理想：若 $x\in(y,x^2)$，令 $y=0$ 就会得到 $x$ 是 $k[x]$ 中 $x^2$ 的倍数，而这样的倍数不含一次项。

因此，在 $A/(y,x^2)$ 中，$x$ 的陪集非零，其平方却是 $x^2$ 的陪集，等于零。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 设 $\mathfrak p$ 为 $A$ 的素理想。由 $e_1e_2=0\in\mathfrak p$，知 $e_1$ 或 $e_2$ 在 $\mathfrak p$ 中；两者不能同时在其中，因为 $e_1+e_2=1$。若 $e_1\in\mathfrak p$，则所有 $(a,0)$ 都在 $\mathfrak p$ 中，因为 $(a,0)=(a,0)e_1$。若 $\mathfrak p$ 还含有某个 $(a,b)$ 且 $b\ne0$，将它乘以 $(0,b^{-1})$ 就得到 $e_2\in\mathfrak p$，矛盾。因此 $\mathfrak p=k\times\{0\}$。交换两个坐标，同理得到 $e_2\in\mathfrak p$ 时 $\mathfrak p=\{0\}\times k$。

这两个理想分别是第二坐标投影和第一坐标投影的核，两个商环都是域 $k$，所以它们确实都是素理想。记 $\mathfrak p_1=k\times\{0\}$、$\mathfrak p_2=\{0\}\times k$。则 $e_1$ 只在 $\mathfrak p_1$ 中，$e_2$ 只在 $\mathfrak p_2$ 中，故
$$
D_A(e_1)=\{\mathfrak p_2\},\qquad D_A(e_2)=\{\mathfrak p_1\}.
$$
两个单点集都是开集，因此全部四个子集都是开集：空集、两个单点集和全谱。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 闭集 $V_A(\mathfrak p)$ 包含点 $\mathfrak p$。若另一个闭集 $V_A(I)$ 也包含这个点，则 $I\subseteq\mathfrak p$。因而任何包含 $\mathfrak p$ 的素理想都包含 $I$，即 $V_A(\mathfrak p)\subseteq V_A(I)$。所以 $V_A(\mathfrak p)$ 是含该点的最小闭集，正是 $\{\mathfrak p\}$ 的闭包。

在 $R=k[t]$ 中，点 $(0)$ 属于每个 $D_R(f)$，其中 $f\ne0$。其他任何素理想都含有某个非零元素 $h$，因而不属于 $D_R(h)$。所以
$$
\bigcap_{0\ne f\in R}D_R(f)=\{(0)\}.
$$
如果右边是开集，基的性质就给出某个 $f\ne0$ 使 $(0)\in D_R(f)\subseteq\{(0)\}$。然而 $tf+1$ 是非常数多项式，取它的一个首一不可约因子 $p$。若 $p$ 也整除 $f$，它就整除 $(tf+1)-tf=1$，不可能。因此 $f\notin(p)$，非零素理想 $(p)$ 也属于 $D_R(f)$，矛盾。故这个交集不是开集。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 对 $F\in\mathbb R[s]$，
$$
F\in\varphi^{-1}((t-b))
\iff F(t^2)\in(t-b)
\iff F(b^2)=0
\iff F\in(s-b^2).
$$
中间和最后两个条件分别用到在 $t$ 和 $s$ 中除以一次多项式的余式。因此 $\varphi^*((t-b))=(s-b^2)$。

$s+1$ 和 $s-1$ 都是一次多项式，各自的 $V_{\mathbb R[s]}$ 闭集就是相应的单点集。由闭集原像公式，所求原像分别为
$$
V_{\mathbb R[t]}((t^2+1)),\qquad V_{\mathbb R[t]}((t^2-1)).
$$
这里，像中的每个元素都是 $t^2+1$ 或 $t^2-1$ 的相应倍式，而生成元本身也在像中，故扩到 $\mathbb R[t]$ 后确实得到这两个主理想。由于 $t^2+1$ 在 $\mathbb R[t]$ 中不可约，而 $t^2-1=(t-1)(t+1)$，上述两个原像依次是
$$
\{(t^2+1)\},\qquad \{(t-1),(t+1)\}.
$$
第一个原像没有由实数代入得到的点，但并不为空。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 每个 $\mathfrak q\in\operatorname{Spec}(A/J)$ 的原像都含 $J$，因为 $J$ 中的元素在商环中变成 $0$。反过来，给定 $\mathfrak p\in V_A(J)$，考虑商环中的理想 $\mathfrak p/J$。对任意 $a\in A$，$\bar a\in\mathfrak p/J$ 当且仅当 $a\in\mathfrak p$，因为 $J\subseteq\mathfrak p$。因此 $\bar 1$ 不在 $\mathfrak p/J$ 中；若 $\bar a\bar b\in\mathfrak p/J$，则 $ab\in\mathfrak p$，所以 $a$ 或 $b$ 属于 $\mathfrak p$。这说明 $\mathfrak p/J$ 是素理想，且 $\pi^{-1}(\mathfrak p/J)=\mathfrak p$。另一方面，$\pi$ 是满射，所以 $\pi(\pi^{-1}(\mathfrak q))=\mathfrak q$。由此得到 $\operatorname{Spec}(A/J)$ 到 $V_A(J)$ 的双射。

子空间 $V_A(J)$ 的基本开集是 $V_A(J)\cap D_A(f)$，其中 $f\in A$：子空间的开集是 $V_A(J)$ 与原空间的开集之交，而后者是主开集的并。由主开集原像公式，
$$
(\pi^*)^{-1}\bigl(V_A(J)\cap D_A(f)\bigr)=D_{A/J}(\bar f).
$$
所以这个双射连续。每个 $A/J$ 中的元素都可以写作 $\bar f$，而双射把 $D_{A/J}(\bar f)$ 送到 $V_A(J)\cap D_A(f)$。因此它也把任意开集送到子空间中的开集，逆映射连续，故为同胚。

若 $J=A$，则 $A/J$ 是零环，$V_A(J)=V_A(A)=\varnothing$，此时是两个空空间之间的同胚。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 对 $(a,b)\in\mathbb C^2$，记 $\mathfrak p_{(a,b)}$ 为代入 $(a,b)$ 所得的素理想。它属于 $U$ 当且仅当 $a\ne0$ 或 $b\ne0$。若 $U=D_R(f)$，则 $f(0,0)=0$，而 $f$ 在其余每个复平面点都不为零。

若 $f$ 不依赖 $y$，则 $f(0,1)=f(0,0)=0$，已经矛盾。否则可写成
$$
f(x,y)=c_m(x)y^m+c_{m-1}(x)y^{m-1}+\cdots+c_0(x),
\qquad m\ge1,\quad c_m\ne0.
$$
非零一元多项式只有有限多个根：每除去一个对应于某个根的一次因子，次数下降，而其他不同的根仍是余下因子的根。因此可以选取 $a\in\mathbb C$，使 $a\ne0$ 且 $c_m(a)\ne0$。此时 $f(a,y)$ 是次数为 $m$ 的复多项式，由代数基本定理存在 $b\in\mathbb C$ 使 $f(a,b)=0$。由于 $a\ne0$，这个零点不是原点，仍然矛盾。故 $U$ 不是主开集。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 两个分式相等。交叉相乘的差是 $\bar 1-\bar 2^2=-\bar 3$，虽然它在 $R$ 中不为零，但取分母集中的因子 $\bar 4=\bar 2^2$ 后，有 $\bar 4(-\bar 3)=0$。

若 $\bar a$ 属于自然同态的核，则存在 $n\ge 0$ 使 $12\mid 2^n a$，因而 $3\mid a$。反过来，若 $3\mid a$，则 $12\mid 4a$，所以 $\bar a$ 确实在核中。故核为理想 $(\bar 3)$。

模 $3$ 的同态 $R\to\mathbb Z/3\mathbb Z$ 把 $\bar 2$ 送到单位，因而延拓为 $R_{\bar 2}\to\mathbb Z/3\mathbb Z$。仅用分母为 $1$ 的分式就能取遍目标环，所以延拓满射。若 $\bar a/\bar 2^n$ 的像为零，其分母的像可逆，故 $3\mid a$。由前面的核计算，$\bar a/1=0$，因此原分式也为零。延拓单射，故 $R_{\bar 2}\cong\mathbb Z/3\mathbb Z$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** $I\subseteq(v)$，而每个 $u^n$ 在 $A/(v)\cong k[u]$ 中都非零，故 $I$ 与分母集不交。

若 $a\in(I^e)^c$，则存在 $n\ge 0$ 使 $u^n a\in I\subseteq(v)$。模掉 $(v)$ 后，在整环 $k[u]$ 中可由 $u^n\bar a=0$ 推出 $\bar a=0$，所以 $a\in(v)$。反过来，若 $a\in(v)$，则 $u^2a\in(u^2v)\subseteq I$，故 $a\in(I^e)^c$。因此 $(I^e)^c=(v)$。该理想严格大于 $I$：若 $v\in I$，令 $u=0$ 就会得到 $v\in(v^2)\subseteq k[v]$，但 $(v^2)$ 中每个多项式的一次项系数都为零。

由于 $(J^c)^e=J$，取 $J=I^e$ 得 $I^e=(v)^e$。理想 $(v)$ 是与分母集不交的素理想，因为它的商环为整环 $k[u]$。由素理想对应，$I^e$ 是素理想。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 记 $B=(A_f)_{g/1}$、$C=A_{fg}$。在 $B$ 中，$f,g$ 的像都可逆，因此 $fg$ 的像可逆。由泛性质得到与 $A$ 的自然同态相容的映射 $C\to B$。反过来，在 $C$ 中，$f/1$ 的逆是 $g/(fg)$，$g/1$ 的逆是 $f/(fg)$。先延拓 $A\to C$ 得到 $A_f\to C$，再对 $g/1$ 延拓，得到 $B\to C$。

复合 $C\to B\to C$ 在 $A$ 的像上等于恒等映射，故由 $C$ 的泛性质，它就是恒等映射。复合 $B\to C\to B$ 也固定 $A$ 的像，因而固定 $f$ 的像的逆，继而固定每个来自 $A_f$ 的分式。它还固定 $g/1$ 的像的逆，所以固定 $B$ 的全部分式。两个映射因此互逆。按所写的逆元，$B\to C$ 将分式送到
$$
\frac{a/f^m}{(g/1)^n}
\longmapsto
\frac{a g^m f^n}{(fg)^{m+n}}.
$$

在素谱上，第二步对应 $D_{A_f}(g/1)$；再沿 $A\to A_f$ 收缩，该开集被送到 $D_A(f)\cap D_A(g)=D_A(fg)$。从 $B$ 分两步收缩或沿复合同态直接收缩，得到的是同一个理想；这与 $C$ 对应 $D_A(fg)$ 一致。上述泛性质和开集公式也适用于零环。例如 $fg$ 幂零时，两个环都是零环，对应开集为空。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 两个理想都是素理想，因为 $A/\mathfrak p\cong k[x]$、$A/\mathfrak m\cong k$。由于 $x\notin\mathfrak p$，$x/1$ 在 $A_\mathfrak p$ 中是单位，故 $xy=0$ 给出 $y/1=0$。若 $y/1$ 在 $A_\mathfrak m$ 中也为零，则存在 $s\notin\mathfrak m$ 使 $sy=0$。对这一等式令 $x=0$，会得到 $k[y]$ 中的等式 $s(0,y)y=0$。但 $s\notin\mathfrak m$ 表明 $s(0,0)\ne 0$，所以 $s(0,y)\ne 0$，与 $k[y]$ 是整环矛盾。

代入 $y=0$ 给出 $A\to k[x]\subseteq k(x)$。$\mathfrak p$ 外的元素都被送到非零多项式，故该映射延拓到 $A_\mathfrak p$。任意有理函数 $b(x)/c(x)$（$c(x)\ne 0$）都由同名分式得到，所以延拓满射。若 $a/s$ 映到零，则 $a$ 在 $k[x]$ 中的像为零，亦即 $a\in(y)$。既然 $y/1=0$，就有 $a/1=0$，从而 $a/s=0$。因此 $A_\mathfrak p\cong k(x)$。

由命题 3.7，$A_\mathfrak m$ 的唯一极大理想是 $\mathfrak m A_\mathfrak m=(x/1,y/1)$。原点求值把每个 $s\notin\mathfrak m$ 送到 $k$ 中的非零元，故延拓为 $a/s\mapsto a(0,0)/s(0,0)$。该映射由常数取得满射，其核恰是分子属于 $\mathfrak m$ 的分式，即 $\mathfrak m A_\mathfrak m$。所以商域为 $k$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 每个素理想 $\mathfrak q$ 至少含 $x,y$ 中的一个，因为 $xy=0$。若两个都含，则也含 $h$；若只含其中一个，则不能含 $h$，否则相减便会得到另一个也在 $\mathfrak q$ 中。因此 $D_A(h)=D_A(x)\cup D_A(y)$，并且两块不交。

在 $A_x$ 中 $h/1=x/1$，在 $A_y$ 中 $h/1=y/1$，二者都是单位。由泛性质得到自然映射 $\rho:A_h\to A_x\times A_y$。在 $A_h$ 中，
$$
1-e=\frac yh,\qquad e(1-e)=\frac{xy}{h^2}=0,
$$
所以 $e^2=e$。它在两个因子中的像分别是 $1,0$，而 $1-e$ 的像分别是 $0,1$。因此任意一对分式 $(a/x^r,b/y^s)$ 都有原像
$$
e\frac{a}{h^r}+(1-e)\frac{b}{h^s}.
$$
这证明了 $\rho$ 满射。

若 $a/h^n$ 在两个因子中都映为零，则由分式的相等判据，存在 $r,s\ge 0$ 使 $x^ra=0$ 且 $y^sa=0$。取 $N\ge\max\{1,r,s\}$。因为 $xy=0$，展开 $(x+y)^N$ 时每个混合项都为零，故
$$
h^Na=(x^N+y^N)a=0.
$$
这里 $h^N$ 是 $A_h$ 的分母集中的元素，因此 $a/h^n=0$。于是 $\rho$ 的核为零，它是同构。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 题解。** 因为 $t+(1-t)=1$，没有素理想同时包含 $t$ 和 $1-t$，所以两片覆盖 $X$。在 $D(t)$ 上，$t^2+t^3=t^2(1+t)$，第一片的截面等于 $1+t$ 的限制。在 $D(1-t)$ 上，$1-t^2=(1-t)(1+t)$，第二片也是同一整体截面的限制。由命题 4.4，唯一的拼接就是 $1+t\in k[t]\cong\mathcal O_X(X)$，这里的同构来自定理 4.6。

若第二片改为 $1/(1-t)$，就在交集中的点 $(0)$ 处比较。两者在 $k(t)$ 中的差为
$$
\frac{1}{1-t}-(1+t)=\frac{t^2}{1-t}\ne 0.
$$
它们在交集上的限制不同；任何整体截面的两片限制在交集上都必须相同，所以不能拼接。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 题解。** 因为 $\varepsilon^2=0$，每个素理想都包含 $\varepsilon$。又因为 $A/(\varepsilon)\cong k$，含 $\varepsilon$ 的真理想只能是 $(\varepsilon)$：它在这个域里的像必须是零理想。因此 $X$ 只有点 $\mathfrak p=(\varepsilon)$，且 $D(\varepsilon)=\varnothing$。由定理 4.6 和命题 4.4，
$$
\mathcal O_X(X)\cong A,\qquad \mathcal O_X(D(\varepsilon))=0.
$$

不在 $\mathfrak p$ 中的元素形如 $a+b\varepsilon$，其中 $a,b\in k$ 且 $a\ne 0$。它的逆元是 $a^{-1}-a^{-2}b\varepsilon$，相乘可得 $1$。所以局部化 $A\to A_{\mathfrak p}$ 只倒置已经可逆的元素，是同构。$z\notin(z^2)$，故 $\varepsilon\ne 0$；两个整体截面在 $A_{\mathfrak p}$ 中的取值不同。但在剩余域 $A_{\mathfrak p}/\mathfrak p A_{\mathfrak p}\cong k$ 中，两个像都是零。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 题解。** 先求 $x$ 的零化理想。若 $h\in k[x,y]$ 的类在 $A$ 中乘 $x$ 得到零，则在多项式环中有 $hx=qxy$，其中 $q\in k[x,y]$。多项式环是整环，可以消去 $x$，得 $h=qy$。反过来，$y$ 的倍数在 $A$ 中都乘 $x$ 得零。因此 $x$ 的零化理想恰为 $(y)$。

按局部化的零判据，$x/1=0$ 于 $A_{\mathfrak p}$ 当且仅当 $(y)$ 中有元素不在 $\mathfrak p$ 中。这等价于 $y\notin\mathfrak p$，所以所求点集是 $D(y)$。

在剩余域中，若 $x\in\mathfrak p$，则 $x/1$ 的像为零；若 $x\notin\mathfrak p$，则 $x/1$ 是单位，在非零的剩余域中仍是单位。故第二个点集是 $V(x)=\{\mathfrak p:x\in\mathfrak p\}$。由 $xy=0$ 和素性，$D(y)\subseteq V(x)$。商环 $A/(x,y)\cong k$，所以 $(x,y)$ 是一点；它在 $V(x)$ 中，却不在 $D(y)$ 中。包含是严格的。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 题解。** 由 $e^2=e$ 得 $e(1-e)=0$。每个素理想至少含 $e$、$1-e$ 中的一个，又不能同时含两者，因为它们的和是 $1$。所以 $D(e)$ 与 $D(1-e)$ 不交且覆盖 $X$。在 $D(e)$ 上，$e$ 在各点的局部环里是单位，由 $e^2=e$ 得其取值为 $1$；在 $D(1-e)$ 上，由 $1-e$ 可逆和 $e(1-e)=0$ 得 $e$ 的取值为 $0$。因此
$$
ea+(1-e)b
$$
在两片上分别限制为所给的截面，由命题 4.4，它就是唯一的拼接。

反过来，在 $U$ 上取 $1$，在 $V$ 上取 $0$。两片交集为空，其截面环为零环，故这两个截面相容。命题 4.4 给出唯一的整体拼接，利用定理 4.6 把它记为 $e\in A$。因为它逐点只取 $0$ 或 $1$，其平方等于自身，故 $e^2=e$。对任意 $\mathfrak p\in X$，若 $e\notin\mathfrak p$，则 $e/1$ 在 $A_{\mathfrak p}$ 中可逆；若 $e\in\mathfrak p$，则 $e/1$ 属于真理想 $\mathfrak p A_{\mathfrak p}$，不是单位。因此 $D(e)=U$，同理 $D(1-e)=V$。凡是满足这两个主开集条件的幂等元，都按前半题的计算在 $U$ 上取 $1$、在 $V$ 上取 $0$，故由拼接唯一性知它就是 $e$。论证也适用于某一片为空的情形。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 题解。** 点 $(0)$ 属于 $U$，而 $A\to A_{(0)}=k(x,y)$ 是整环到其分式域的嵌入。因此，一个整体截面若限制到 $U$ 为零，就已经是零，所给限制同态是单射。

任取 $s\in\mathcal O_X(U)$。由定理 4.6，两片上的限制可分别写成 $a/x^m$ 和 $b/y^n$，其中 $a,b\in A$，$m,n\ge 0$。由于 $(0)$ 属于交集，两式在 $k(x,y)$ 中相等，所以
$$
y^n a=x^m b.
$$
若 $m>0$，模 $(x)$ 后得到 $y^n\bar a=0$ 于整环 $k[y]$，故 $a=xa_1$。在原等式中消去 $x$，得 $y^n a_1=x^{m-1}b$。重复 $m$ 次，得 $a=x^m c$，其中 $c\in A$；若 $m=0$，直接取 $c=a$。代回并消去 $x^m$，得 $b=y^n c$。所以 $s$ 和整体截面 $c$ 的限制在两片上都相同，由命题 4.4，它们在 $U$ 上相同。这证明了满射性。

若 $U=D(f)$，按定理 4.6，刚证明是同构的限制同态就是局部化映射 $A\to A_f$。由于 $f$ 的像可逆，同构迫使 $f$ 本身在 $A$ 中可逆，于是 $D(f)=X$。但 $(x,y)$ 是素理想且不在 $U$ 中，矛盾。因此 $U$ 不是主开集。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** $s^2+1$ 是没有实根的二次多项式，故不可约，在 $\mathbb R[s]$ 中生成极大理想。在 $B/\mathfrak q$ 中，$s^2$ 的像是 $-1$，所以 $h(s^2)$ 模 $\mathfrak q$ 的值是 $h(-1)$。非零实常数在这个商环中不为零，故由命题 5.2，
$$
f_\varphi(\mathfrak q)=\{h(t):h(-1)=0\}=(t+1)=\mathfrak p.
$$
同一命题给出 $f_\varphi^{-1}(D_A(t+1))=D_B(s^2+1)$，而 $1/(t+1)$ 拉回为 $1/(s^2+1)$。点 $\mathfrak q$ 不在这个逆像中。

两个茎的剩余域分别是 $A/\mathfrak p\cong\mathbb R$ 和 $B/\mathfrak q=\mathbb R[s]/(s^2+1)$。理由是两理想都是极大理想，茎中允许的分母模相应理想后都非零，因而可在商域中取逆。把分子分母分别取模得到满射，其核恰为茎环的极大理想。由命题 5.2 的茎公式，$h(t)/g(t)$ 拉回后在 $B/\mathfrak q$ 中的值是 $h(-1)/g(-1)$。因此诱导的域同态是 $\mathbb R\hookrightarrow\mathbb R[s]/(s^2+1)$，即把实数送到其常数类。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 由定理 5.4 和命题 5.2，所求态射对应于满足 $\ker\varphi=\mathfrak p$ 的保幺同态 $\varphi:A\to K$，因为 $\operatorname{Spec}K$ 的唯一素理想是 $(0)$。此时 $\mathfrak p$ 外的元素被送到 $K$ 的非零元素。由局部化的泛性质，$\varphi$ 唯一延拓为
$$
A_{\mathfrak p}\longrightarrow K,\qquad a/v\longmapsto\varphi(a)/\varphi(v).
$$
延拓的核恰是分子属于 $\mathfrak p$ 的分式，即 $\mathfrak p A_{\mathfrak p}$，所以它诱导保幺域同态 $\kappa(\mathfrak p)\to K$。

反过来，给定保幺域同态 $\eta:\kappa(\mathfrak p)\to K$，令
$$
\varphi(a)=\eta\bigl(\overline{a/1}\bigr)\qquad(a\in A),
$$
其中横线表示模 $\mathfrak p A_{\mathfrak p}$ 的类。域的保幺同态是单射，因而 $\varphi(a)=0$ 当且仅当 $a/1\in\mathfrak p A_{\mathfrak p}$，也就是 $a\in\mathfrak p$。于是 $F_\varphi$ 把唯一一点送到 $\mathfrak p$。从 $\varphi$ 延拓再取商，不改变它在 $A$ 上的值；从 $\eta$ 出发再做延拓和取商，也不改变 $\eta$ 在任何分式类上的值，因为分母的逆元必须送到其像的逆元。因此两种构造互逆。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 因为 $u/1$ 在 $A_u$ 中是单位，每个素理想的收缩都不含 $u$。反过来，对 $\mathfrak p\in D_A(u)$，$u/1$ 在 $A_{\mathfrak p}$ 中是单位，故有延拓 $A_u\to A_{\mathfrak p}$。把 $\mathfrak p A_{\mathfrak p}$ 沿该同态取逆像，得到 $A_u$ 的一个素理想；由 5.2 节的分子判别，它收缩为 $\mathfrak p$。任何收缩为 $\mathfrak p$ 的素理想 $\mathfrak q$ 都必须满足
$$
a/u^n\in\mathfrak q\quad\Longleftrightarrow\quad a/1\in\mathfrak q
\quad\Longleftrightarrow\quad a\in\mathfrak p,
$$
故这个 $\mathfrak q$ 唯一。点映射因而双射到 $D_A(u)$。它由命题 5.2 连续，而且把主开集 $D_{A_u}(a/u^n)$ 送到 $D_A(a)\cap D_A(u)$，所以也是开映射。

开子空间 $D_A(u)$ 的开集也是 $\operatorname{Spec}A$ 的开集，在这些开集上使用 $F_\lambda$ 的截面拉回即可。取 $D_A(u)$ 的基开集 $D_A(ua)$（$a\in A$）。由命题 5.2，拉回在这个开集上是
$$
A_{ua}\longrightarrow (A_u)_{\lambda(ua)}.
$$
在 $A_{ua}$ 中，$ua$ 可逆，故 $u$ 也可逆，其逆元是 $a/(ua)$。因此 $A\to A_{ua}$ 先延拓到 $A_u$，再延拓到 $(A_u)_{\lambda(ua)}$，给出反向同态。两个复合都固定 $A$ 的像和各自反演的元素的逆元；这些元素生成相应的局部化，故两个复合都是恒等。

基开集上的拉回与限制相容，因此它们的逆同态也与限制相容。任意开集上的截面可在这些基开集上用逆同态送回，所得截面在交集上一致，由层的粘合公理得到唯一的逆映射。这给出层同构，其茎同构保持唯一的极大理想，故得到局部环空间同构。若 $u$ 幂零，则两边都是空的，截面环都是零环，也符合上述结论。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 由命题 5.2，$i$ 的点映射是沿 $\pi$ 取逆像，所得素理想都含 $I$。对任何含 $I$ 的素理想 $\mathfrak p$，$\mathfrak p/I$ 是 $A/I$ 的素理想，因为 $(A/I)/(\mathfrak p/I)\cong A/\mathfrak p$ 是整环；它是收缩为 $\mathfrak p$ 的唯一理想，因为 $\pi$ 满射。所以点映射是到 $V_A(I)$ 的双射。它连续，并把 $D_{A/I}(\bar a)$ 送到 $V_A(I)\cap D_A(a)$，故是到该子空间的同胚。

由定理 5.4，$F_\varphi=i\circ H$ 等价于存在保幺同态 $\psi:A/I\to B$ 使 $\varphi=\psi\circ\pi$。若这样的 $\psi$ 存在，$I$ 必被 $\varphi$ 送到零。若 $I\subseteq\ker\varphi$，公式 $\psi(a+I)=\varphi(a)$ 不依赖代表元，给出所需的同态，且因 $\pi$ 满射而唯一。定理 5.4 随即给出 $H$ 的存在与唯一性。

取固定 $k$ 且满足 $\varphi(t)=\bar e$ 的同态。由于 $\bar e^2=0$，$B$ 的每个素理想都含 $\bar e$，因此每个收缩都含 $t$，点映射的像落在 $V_A((t))$ 中。但 $e\notin(e^2)$，故 $\bar e\ne0$，所以 $(t)$ 不包含在 $\ker\varphi$ 中，不能作所要求的分解。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 令 $Y=\operatorname{Spec}B$。由于 $uB+vB=B$，真理想不能同时含 $u,v$，所以 $D_B(u)$ 与 $D_B(v)$ 覆盖 $Y$，交集为 $D_B(uv)$。由 5.2 节所用的主开集截面定理，交集上的限制就是到 $B_{uv}$ 的两个典范同态。因此对每个 $a\in A$，$\alpha_u(a),\alpha_v(a)$ 是在交集上一致的两个截面。层的粘合公理给出唯一的全局截面，再由已证的仿射全局截面定理，把它识别为 $B$ 中的元素 $\alpha(a)$。

对于任意 $a,b\in A$，$\alpha(a+b)$ 与 $\alpha(a)+\alpha(b)$ 在每片上的限制都相等，因为 $\alpha_u,\alpha_v$ 都保加法。由粘合的唯一性，两者相等。同理，$\alpha$ 保乘法和单位。任何满足要求的同态在每个 $a$ 上都必须给出同一粘合截面，故 $\alpha$ 唯一。

按练习 5.3，$D_B(u)$ 与 $D_B(v)$ 的开子空间分别由 $\operatorname{Spec}B_u$ 与 $\operatorname{Spec}B_v$ 表示，它们到 $Y$ 的包含对应于各自的局部化同态。由定理 5.4 的复合规则，$F_\alpha$ 与两个包含复合，恰得 $F_{\alpha_u}$ 与 $F_{\alpha_v}$。反过来，任何延拓的全局截面同态都必须在两片上给出 $\alpha_u,\alpha_v$，故只能是 $\alpha$；定理 5.4 保证延拓的态射也唯一。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 题解。** 取 $(i,j,\ell)=(1,2,3)$。定义 6.1 的式 (6.1) 第一行要求
$$
\varphi_{12}(U_{12}\cap U_{13})=U_{21}\cap U_{23}.
$$
左边为空，因为 $U_{13}=\varnothing$；右边是整张 $X_2$，含有一个点。因此失败的是三重相容中关于重叠范围的条件，不是两两互逆条件。

若取生成的等价关系，第一张图的点与第二张图的点等价，第二张图的点又与第三张图的点等价。传递性把三个点归入同一个等价类。于是第一、三张图的像在商中有一个共同点，原先指定的空重叠变成了整张图。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 题解。** $s\mapsto t$ 在两个 Laurent 多项式环之间给出同构，反向拉回为 $t\mapsto s$。两张图满足定义 6.1，故由命题 6.3 可以粘合。按该命题的截面公式，全局函数是满足 $f(t)=g(t)$ 于 $k[t,t^{-1}]$ 的对 $(f(t),g(s))$。由于 $k[t]\hookrightarrow k[t,t^{-1}]$，这等价于 $f$ 与 $g$ 的各项系数相同。因此
$$
k[z]\xrightarrow{\ \sim\ }\Gamma(L,\mathcal O_L),
\qquad h(z)\longmapsto(h(t),h(s)).
$$

两个原点都没有进入重叠，故是 $L$ 中的不同点。它们的剩余域都自然识别为 $k$，上面这个全局函数在两点的值却都是 $h(0)$。特别地，两点的取值映射具有同一个核。

这在仿射概形上不可能。前文“结构层与仿射概形”的茎公式说，对任意交换含幺环 $B$ 和 $\mathfrak p\in\operatorname{Spec}B$，茎是 $B_{\mathfrak p}$，其极大理想是 $\mathfrak pB_{\mathfrak p}$。全局函数在 $\mathfrak p$ 的取值映射是 $B\to B_{\mathfrak p}/\mathfrak pB_{\mathfrak p}$。属于 $\mathfrak p$ 的元素取值为零，不属于 $\mathfrak p$ 的元素在局部化后是单位，取值非零。因此取值的核就是 $\mathfrak p$，不同点必有不同的核。故 $L$ 不仿射。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 题解。** 由定义 6.4 和主开集公式，$\Gamma(W,\mathcal O_W)=k[t,t^{-1}]$。设两个非零 Laurent 多项式的最低、最高指数分别为 $m,M$ 和 $n,N$。在乘积中，最低和最高指数分别是 $m+n$ 和 $M+N$，因为对应的系数各由一对非零系数相乘得到。若乘积为 $1$，则 $m+n=M+N=0$，所以 $(M-m)+(N-n)=0$。两项都非负，故各为零。反过来，单项式 $ct^r$ 在 $c\ne 0$ 时有逆 $c^{-1}t^{-r}$。因此全部单位恰为
$$
ct^r,\qquad c\in k^\times,\quad r\in\mathbb Z.
$$

在 $0$ 处，若 $r\ge 0$，$ct^r$ 是整张 $U$ 上的正则函数。若 $r=-d<0$，把假定存在的延拓限制在含 $0$ 的 $D_U(g)$ 上，其中 $g(0)\ne 0$，并写成 $h(t)/g(t)^m$。与 $ct^{-d}$ 在 $D_U(tg)$ 上比较，按例题 6.5 的清分母方法，得到 $t^d h(t)=c g(t)^m$。代入 $t=0$ 即得矛盾。因此能延到 $0$ 当且仅当 $r\ge 0$。在 $\infty$ 处，同一函数写成 $cs^{-r}$，在 $V$ 上对坐标 $s$ 应用刚才的判定，得到能延拓当且仅当 $r\le 0$。

若 $r>0$，任何到 $0$ 的延拓在含 $0$ 的主开邻域上都等于 $ct^r$：从该邻域限制到与 $W$ 的交集，是整环的单射局部化。因而延拓在 $0$ 的值是零，不能可逆。在 $\infty$ 处，$r<0$ 时同理。故无论在哪一个端点，能延为单位的恰是 $r=0$ 的非零常数。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 题解。** 令 $B_1=D_U(t-a)$，$B_2=D_V(1-as)$。由于 $(t-a)$ 是极大理想，$B_1=U\setminus\{p_a\}$。在 $U\cap V$ 上，$1-as=s(t-a)$，其中 $s$ 可逆，所以 $B_2$ 在 $U$ 中只遇到 $B_1$ 中的点。$B_2$ 又包含 $U$ 之外唯一的点 $\infty$，故 $\mathbf P^1_k\setminus\{p_a\}=B_1\cup B_2$，确实是开集。

在 $B_1$ 上，$u\mapsto 1/(t-a)$ 给出到 $D(u)\subset\operatorname{Spec}k[u]$ 的同构。按主开集公式和仿射态射对应，其逆由 $t\mapsto a+u^{-1}$ 给出。在 $B_2$ 上，$u\mapsto s/(1-as)$ 给出到 $D(1+au)$ 的同构，逆由 $s\mapsto u/(1+au)$ 给出。这里 $1+au$ 拉回为 $1/(1-as)$，而 $1-as$ 在反向环映射下成为 $1/(1+au)$，所以两个局部化上的映射都有定义，复合在坐标上是恒等。

在 $B_1$ 中，$1+au$ 拉回为 $t/(t-a)$，故其可逆处恰是 $B_1\cap B_2$。在 $B_2$ 中，$u$ 拉回为 $s/(1-as)$，其可逆处也是 $B_1\cap B_2$。两张图因而都把重叠映到 $D(u)\cap D(1+au)$，并且在重叠上
$$
\frac{1}{t-a}=\frac{s}{1-as}.
$$
所以两个局部同构在重叠上相同。目标中的两个开集覆盖 $\operatorname{Spec}k[u]$，因为没有素理想同时含有 $u$ 和 $1+au$。由命题 6.3，局部同构及其逆分别粘成全局态射，二者的复合在各张图上是恒等，故互为逆。$a=0$ 时 $B_2=V$，同一构造仍适用。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 题解。** 记结构态射为 $\pi:\mathbf P^1_k\to\operatorname{Spec}k$。由仿射图的全局截面公式，$\Gamma(Y,\mathcal O_Y)=A$；由命题 6.6，$\pi^*$ 把 $k$ 同构到 $\mathbf P^1_k$ 的全局截面环。于是 $F$ 的全局拉回给出同态
$$
\lambda=(\pi^*)^{-1}\circ F^*:A\longrightarrow k.
$$
因为 $F$ 是 $k$-态射，$\lambda$ 与结构同态 $k\to A$ 的复合是 $\mathrm{id}_k$。由前文的仿射态射对应，$\lambda$ 给出一个 $k$-态射 $y:\operatorname{Spec}k\to Y$。

在仿射图 $U$ 上，$F|_U$ 的拉回是 $\lambda$ 后接常数嵌入 $k\to k[t]$，因为全局常数限制到 $U$ 仍是同一常数。这也正是 $(y\circ\pi)|_U$ 的拉回。两端都是仿射概形，故这两个限制态射相等。在 $V$ 上用常数嵌入 $k\to k[s]$ 得到同样的等式。由命题 6.3 中态射粘合的唯一性，$F=y\circ\pi$。任何这样的分解在全局截面上都迫使 $y^*=\lambda$，所以 $y$ 唯一。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 若一个素理想包含 $12=2^2\cdot3$，由素性，它包含 $2$ 或 $3$。理想 $(2)$ 和 $(3)$ 的商都是域，所以二者都是极大理想，也是素理想。因此
$$
V_{\mathbb Z}((12))=\{(2),(3)\},\qquad
\sqrt{(12)}=(2)\cap(3)=(6).
$$
这里根的公式用到命题 7.4.3，而一个整数同时被 $2$ 和 $3$ 整除，恰好等价于被 $6$ 整除。

由命题 7.2.2，在对应于 $(2)$ 的点处，茎是 $\mathbb Z_{(2)}/(12)\mathbb Z_{(2)}$。因为 $3$ 在 $\mathbb Z_{(2)}$ 中可逆，$(12)\mathbb Z_{(2)}=(4)\mathbb Z_{(2)}$。根据引理 7.2.1，这个商是把 $\mathbb Z/4\mathbb Z$ 中所有奇数的像变成单位得到的环。这些像已经是单位，因此由局部化泛性质，茎就是 $\mathbb Z/4\mathbb Z$。在对应于 $(3)$ 的点处，$4$ 可逆，故 $(12)\mathbb Z_{(3)}=(3)\mathbb Z_{(3)}$；模 $3$ 后，所有不被 $3$ 整除的分母已经是单位，所以这个茎是 $\mathbb Z/3\mathbb Z$。

取全局截面 $6+(12)\in\mathbb Z/(12)$。它不为零，而平方为 $36+(12)=0$。它在第一个茎中的像是 $2+(4)\ne0$，在第二个茎中的像是 $0+(3)$。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 素理想包含 $xy$ 当且仅当包含 $x$ 或 $y$，因此
$$
V_A(I)=V_A((x))\cup V_A((y)).
$$
在 $A_x$ 中，$x$ 可逆，所以 $(xy)A_x=(y)A_x$。由命题 7.2.2，在 $i^{-1}(D_A(x))$ 上的截面环是 $A_x/(y)A_x$；由引理 7.2.1，这也就是先令 $y=0$ 再使 $x$ 可逆得到的 $k[x,x^{-1}]$。在 $A_y$ 中，$y$ 可逆，故 $(xy)A_y=(x)A_y$，同理得到 $i^{-1}(D_A(y))$ 上的截面环 $k[y,y^{-1}]$。两开集的交是 $i^{-1}(D_A(xy))$。没有包含 $xy$ 的素理想能同时落在 $D_A(xy)$ 中，所以此交为空，截面环是零环。

由于 $A/(x,y)\cong k$，$\mathfrak p=(x,y)$ 是包含 $I$ 的素理想。由命题 7.2.2，$Y$ 在 $\mathfrak p/I$ 处的茎是
$$
k[x,y]_{(x,y)}/(xy)k[x,y]_{(x,y)}.
$$
$x,y$ 的像的乘积由定义为零。若 $x$ 的像为零，引理 7.2.1 中的等零判据给出 $s\notin(x,y)$，使 $sx\in(xy)$。写 $sx=rxy$，在整环 $k[x,y]$ 中约去 $x$，得到 $s=ry\in(x,y)$，矛盾。若 $y$ 的像为零，则有 $s'\notin(x,y)$ 使 $s'y=r'xy$；约去 $y$ 得 $s'=r'x\in(x,y)$，也矛盾。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** “仿射概形的态射”中的对应适用于任意两个仿射概形：它们之间的概形态射与反方向的保幺环同态一一对应，且复合的次序反转。因此 $h=i\circ g$ 等价于存在保幺同态 $\psi:A/I\to R$，使 $\phi=\psi\circ\pi$，其中 $\pi:A\to A/I$ 是商映射。若这样的 $\psi$ 存在，则 $I\subseteq\ker\phi$。反过来，若 $I\subseteq\ker\phi$，公式 $\psi(a+I)=\phi(a)$ 不依赖代表元，给出所需的保幺同态。由于 $\pi$ 满射，这个公式也是唯一可能的公式。因此第一个条件等价于 $I\subseteq\ker\phi$，且分解存在时唯一。

对于第二个条件，点 $\mathfrak q\in\operatorname{Spec}R$ 的像是 $\phi^{-1}(\mathfrak q)$。所以像包含在 $V_A(I)$ 中，当且仅当对每个 $\mathfrak q\in\operatorname{Spec}R$ 都有 $\phi(I)\subseteq\mathfrak q$。由命题 7.4.3 对零理想的情形，这等价于 $\phi(I)$ 中的每个元素都是幂零元。

例如取 $A=k[t]$、$I=(t)$、$R=k[u]/(u^2)$，令 $\phi(t)=\bar u$。$\phi(I)$ 中每个元素都是 $\bar u$ 的倍数，平方为零，故点映射的像落在 $V_A(I)$ 中。但 $\bar u\ne0$，所以 $I$ 不包含在 $\ker\phi$ 中，不能分解。若 $R$ 约化，则 $\phi(I)$ 中每个元素都是幂零元就等价于 $\phi(I)=0$，两个条件此时等价。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 若 $a\in I$，在每个 $A_{\mathfrak p}$ 中都有 $a/1\in IA_{\mathfrak p}$，所以它在商环中为零。

反过来，设 $a\notin I$。令 $J=\{b\in A:ba\in I\}$。因 $I$ 对加减和乘以任意环元素封闭，$J$ 也是理想。它包含 $I$，但不含 $1$。由引理 7.4.2，可取一个包含 $J$ 的极大理想 $\mathfrak p$，于是 $\mathfrak p\in V_A(I)$。如果 $a/1$ 在 $A_{\mathfrak p}/IA_{\mathfrak p}$ 中为零，引理 7.2.1 的等零判据会给出某个 $s\notin\mathfrak p$ 使 $sa\in I$。然而 $sa\in I$ 就意味着 $s\in J\subseteq\mathfrak p$，矛盾。因此 $a$ 不属于 $I$ 时，至少有一个茎能检验出来。

如果改用剩余域，对每个 $\mathfrak p\in V_A(I)$，同一个判据表明 $a/1$ 的像为零，当且仅当存在 $s\notin\mathfrak p$ 使 $sa\in\mathfrak p$。由素性，这等价于 $a\in\mathfrak p$；反向可取 $s=1$。因此在所有这些剩余域中为零，等价于 $a$ 属于 $V_A(I)$ 中所有素理想的交，也就是由命题 7.4.3 得到的条件 $a\in\sqrt I$。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 的题解。** 由于 $e^2=e$，每个正次幂都等于 $e$；再由 $2e=0$，可将 $e$ 的系数取成 $0$ 或 $1$。为证唯一性，先令 $T$ 取值为 $0$，得到同态 $B\to\mathbb Z$，它从 $a+ce$ 读出 $a$。再把系数模 $2$ 并令 $T$ 取值为 $1$，得到同态 $B\to\mathbb F_2$，它读出 $a+c$ 的模 $2$ 剩余类。两个同态各自都杀掉定义理想中的 $2T$ 和 $T^2-T$，故都在商环上定义良好。知道 $a$ 后，第二个同态就确定了 $c$。它还表明 $e\neq 0$。自由 $\mathbb Z$-模中，乘以 $2$ 不会杀掉非零元素，因为可对基的各个整数系数逐个检查。因此 $B$ 不是自由 $\mathbb Z$-模。

乘以 $b=a+ce$ 把 $1$ 送到 $a+ce$，把 $e$ 送到 $(a+c)e$。依照引理 8.4 中第 $i$ 行记录第 $i$ 个生成元的像的约定，可取
$$
A=\begin{pmatrix}a&c\\0&a+c\end{pmatrix},
\qquad
\det(UI_2-A)=(U-a)(U-a-c).
$$
引理 8.4 表明这个多项式消去乘以 $b$ 的自同态。将等式作用在 $1$ 上，就得到首一关系 $(b-a)(b-a-c)=0$。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 的题解。** $M$ 由 $(0,1)$ 作为 $k$-模生成，并且 $b(0,c)=(0,0)$ 对每个 $c\in k$ 成立，所以 $bM=0$。若 $b$ 在 $k$ 上满足一条首一关系，向第一因子 $k[t]$ 投影，就会得到同样的首一关系在 $t$ 处成立。这不可能，因为正次数首一多项式代入不定元 $t$ 后，最高次项的系数仍为 $1$。

现在设 $M\subseteq B$ 是有限生成的 $R$-子模，且 $bM\subseteq M$。乘以 $b$ 在 $M$ 上是 $R$-线性自同态，由引理 8.4 有一个首一多项式 $P$ 消去它。这意味着 $P(b)m=0$ 对所有 $m\in M$ 成立。若 $R[b]$ 中只有零元素能消去整个 $M$，便由 $P(b)\in R[b]$ 得到 $P(b)=0$。这就是所需的首一关系。前面的反例里，$b$ 正是一个消去 $M$ 的非零元素。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 的题解。** 取 $b$ 在 $A$ 上的一条首一关系，记其中的低次项系数为 $a_0,\ldots,a_{d-1}\in A$。令 $A_0=R[a_0,\ldots,a_{d-1}]\subseteq A$。这些系数都在 $R$ 上整，所以由命题 8.6，$A_0$ 是有限 $R$-代数。原来的首一关系也说明 $b$ 在 $A_0$ 上整。按命题 8.5，$B$ 中的子代数 $A_0[b]$ 作为 $A_0$-模有限生成；这里 $A_0$ 通过 $A_0\to B$ 作用，不要求该同态单射。

若 $u_i$ 是 $A_0$ 的有限个 $R$-模生成元，$v_j$ 是 $A_0[b]$ 的有限个 $A_0$-模生成元，则乘积 $u_iv_j$ 生成 $R$-模 $A_0[b]$：先将任一元素写成 $v_j$ 的线性组合，再把系数展开成 $u_i$ 的线性组合。因此 $A_0[b]$ 是有限 $R$-代数。命题 8.5 应用于其中的 $b$，就给出它在 $R$ 上的首一关系，这条关系在 $B$ 中也成立。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 的题解。** 在这个 $k[x]$-代数中，$t$ 满足首一关系 $t^2-t-x=0$，而 $t$ 作为代数生成 $k[t]$。由命题 8.6 和定义 8.8，态射有限。由于 $(x)$ 是极大理想，命题 8.10 给出的纤维坐标环是 $k[t]/(t(t-1))$。

考虑求值同态 $k[t]\to k\times k$，$h\mapsto(h(0),h(1))$。多项式 $a+(b-a)t$ 的像为 $(a,b)$，所以同态满射。若 $h$ 在 $0$ 和 $1$ 处的值都是零，先由 $h(0)=0$ 写成 $h=tq$，再由 $q(1)=0$ 知 $q$ 能被 $t-1$ 整除。反过来，$t(t-1)$ 的倍数在两处取值都为零。因此核是 $(t(t-1))$，纤维坐标环同构于 $k\times k$。

两个幂等元 $(1,0)$ 和 $(0,1)$ 的积为零、和为 $1$，所以每个素理想恰好包含其中一个。模去相应幂等元生成的理想，商是域 $k$，故恰有两个素理想。在其中任一点处局部化，没被包含的幂等元变成可逆元，因而等于 $1$；另一个就变成零。于是两个局部环都是 $k$，纤维有两个点且约化。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 的题解。** 若 $b_1,\ldots,b_n$ 生成 $R$-模 $B$，则把任意分式的分子写成这些元素的线性组合，就能看出各 $b_j/1$ 生成 $R_{s_i}$-模 $B_{s_i}$。

反过来，对每个 $i$ 选定一组有限的局部模生成元，并将它们写成分式。令 $N\subseteq B$ 为所有这些分子生成的 $R$-子模。因为只有有限多个 $i$，所以 $N$ 有限生成。任取 $b\in B$。对每个 $i$，将 $b/1$ 表成局部生成元的线性组合并通分，可写成 $n_i/s_i^{d_i}$，其中 $n_i\in N$、$d_i\geq 0$。这里分母记的是 $s_i$ 在 $B$ 中的像。按前文“局部化”中分式相等的条件，存在 $e_i\geq 0$，使 $s_i^{e_i}(s_i^{d_i}b-n_i)=0$。所以 $s_i^{d_i+e_i}b\in N$。必要时再乘一次 $s_i$，可取正整数 $a_i$ 使 $s_i^{a_i}b\in N$。

写 $1=\sum_i r_i s_i$，并令 $L=1+\sum_i(a_i-1)$。展开 $1=(\sum_i r_i s_i)^L$，每一项都含有某个 $s_i^{a_i}$ 作为因子；否则该项中各 $s_i$ 的指数之和至多为 $L-1$。因此 $1$ 属于 $(s_1^{a_1},\ldots,s_m^{a_m})$。将表示 $1$ 的这条线性组合乘以 $b$，便得 $b\in N$。由于 $b$ 任意，$B=N$，故 $B$ 是有限 $R$-代数。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 非零多项式 $h(u)$ 代入 $u=t^2$ 后仍非零，因为不同的幂 $u^j$ 变成不同的幂 $t^{2j}$。所以 $f$ 是单射。由第八章例题 8.11 的奇偶分解，每个 $g(t)\in B$ 唯一写成
$$
g(t)=a(t^2)+t b(t^2),\qquad a,b\in k[u].
$$
它满足 $A$ 上的首一方程 $(T-a(u))^2-u b(u)^2=0$，其中系数沿 $f$ 取像。因此按定义 9.2，$f$ 是整同态。

若 $\mathfrak q$ 躺在 $(u)$ 上方，则 $t^2\in\mathfrak q$，由素性得 $t\in\mathfrak q$。由于 $B/(t)\cong k$，只能有 $\mathfrak q=(t)$。反过来，$h(t^2)$ 属于 $(t)$ 当且仅当 $h$ 的常数项为零，即 $h\in(u)$。所以 $(t)$ 是唯一的上方素理想。在 $B/uB=k[t]/(t^2)$ 中，$t$ 的类非零且平方为零。

零理想是 $B$ 的素理想，由单射性，它躺在 $(0)$ 上方。若 $\mathfrak q$ 是 $B$ 的非零素理想，取非零的 $g(t)\in\mathfrak q$，仍按上述方式分解。则
$$
g(t)g(-t)=a(t^2)^2-t^2 b(t^2)^2
=f\bigl(a(u)^2-u b(u)^2\bigr)
$$
属于 $\mathfrak q$，而且非零：$t\mapsto -t$ 是 $k[t]$ 的自同构，$k[t]$ 又是整环。这个论证在特征 $2$ 时也成立。于是 $f^{-1}(\mathfrak q)$ 含有非零元素。因此 $(0)$ 上方只有 $(0)$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 由命题 9.7，谱映射满射当且仅当 $\ker f$ 包含在 $A$ 的每一个素理想中。第七章命题 7.4.3 对 $I=(0)$ 给出 $\sqrt{(0)}=\bigcap_{\mathfrak p\in\operatorname{Spec}A}\mathfrak p$，并约定空族的交为 $A$。因此上述条件等价于 $\ker f\subseteq\sqrt{(0)}$，也就是核中每个元素都幂零。

例如，取任意域 $k$，令 $A=k[E]/(E^2)$，记 $E$ 的类为 $\varepsilon$。商映射 $A\to A/(\varepsilon)\cong k$ 是整的，因为每个像元素都满足一个一次首一方程。它的核 $(\varepsilon)$ 非零，其中每个元素的平方都为零，所以谱映射满射。

对非零环 $R$，多项式环中的 $T$ 不满足任何 $R$ 系数的首一方程：代入后，最高次项的系数仍是 $1\ne 0$。所以 $R\hookrightarrow R[T]$ 不整。但对任意 $\mathfrak p\in\operatorname{Spec}R$，有
$$
R[T]/\mathfrak pR[T]\cong (R/\mathfrak p)[T].
$$
右边是整环，所以 $\mathfrak pR[T]$ 是素理想。常数多项式在右边的像为零恰好意味着其系数属于 $\mathfrak p$，故该素理想收缩为 $\mathfrak p$。于是谱映射满射。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 若 $a\in\sqrt I$，则某个正整数次幂 $a^n$ 属于 $I$，从而属于 $IB$，故 $a\in\sqrt{IB}\cap A$。

反过来，设 $a\in A\setminus\sqrt I$。由第七章命题 7.4.3 的根理想交式，存在包含 $I$ 而不含 $a$ 的素理想 $\mathfrak p$。由定理 9.5，对整的包含 $A\subseteq B$，存在躺在 $\mathfrak p$ 上方的素理想 $\mathfrak q$。从 $I\subseteq\mathfrak q$ 得到 $IB\subseteq\mathfrak q$，又因 $a\notin\mathfrak q$，$a$ 的任何正整数次幂都不在 $\mathfrak q$ 中。因此 $a\notin\sqrt{IB}$，所求等式成立。

对给定的例子，练习 9.1 给出了 $k[t]$ 中每个元素在 $k[t^2]$ 上的整方程；同一方程的系数也在 $A$ 中，所以 $A\subseteq B$ 是整扩张。$IB=t^2k[t]$。环 $A$ 中的元素恰好是没有一次项的多项式，因为每个次数 $n\ge 2$ 都是 $2$ 或 $3$ 的非负整数倍之和。故 $IB\cap A$ 由 $A$ 中没有常数项的多项式组成，即
$$
IB\cap A=(t^2,t^3)A.
$$
具体地，除 $t^2,t^3$ 两项外，每个 $t^n$（$n\ge 4$）都是 $t^2\cdot t^{n-2}$，其中 $t^{n-2}\in A$。但 $t^3\notin t^2A$：若 $t^3=t^2a$，在整环 $k[t]$ 中约去 $t^2$，会得到 $a=t\notin A$。所以 $I\subsetneq IB\cap A$。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 令 $I=f^{-1}(J)$。若 $\mathfrak q\in V_B(J)$，则 $f^{-1}(\mathfrak q)$ 包含 $I$，所以给定等式的左边包含于右边。

反过来，取包含 $I$ 的素理想 $\mathfrak p\subseteq A$。由引理 9.3，$A/I\to B/J$ 是整的单射。由于 $(A/I)/(\mathfrak p/I)\cong A/\mathfrak p$ 是整环，$\mathfrak p/I$ 是素理想。由定理 9.5，有 $B/J$ 的素理想 $\bar{\mathfrak q}$ 躺在 $\mathfrak p/I$ 上方。令 $\mathfrak q$ 为 $\bar{\mathfrak q}$ 在 $B$ 中的逆像，则 $\mathfrak q$ 是包含 $J$ 的素理想。对每个 $a\in A$，$f(a)\in\mathfrak q$ 当且仅当 $f(a)+J\in\bar{\mathfrak q}$，也就是 $a+I\in\mathfrak p/I$。所以 $f^{-1}(\mathfrak q)=\mathfrak p$，等式得证。

由第二章定义 2.3 和命题 2.4，素谱的闭集都是某个 $V_B(J)$，因此整同态的谱映射是闭映射。对仿射概形之间的有限态射 $\operatorname{Spec}B\to\operatorname{Spec}A$，第八章定义 8.8 要求 $B$ 成为有限生成的 $A$-模；由同章命题 8.6，这样的 $A$-代数整于 $A$。故这里的底层谱映射满足刚证明的闭集像公式，是闭映射。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 假设已经选到收缩为 $\mathfrak p_j$ 的 $\mathfrak q_j$，其中 $0\le j<r$。由引理 9.3，商环同态
$$
A/\mathfrak p_j\longrightarrow B/\mathfrak q_j
$$
是整的单射。$\mathfrak p_{j+1}/\mathfrak p_j$ 是左边的素理想，因为再取商得到整环 $A/\mathfrak p_{j+1}$。由定理 9.5，右边有素理想 $\bar{\mathfrak q}$ 躺在它上方。令 $\mathfrak q_{j+1}$ 为 $\bar{\mathfrak q}$ 在 $B$ 中的逆像，则 $\mathfrak q_{j+1}$ 是包含 $\mathfrak q_j$ 的素理想，而 $a\in A$ 的像属于 $\mathfrak q_{j+1}$ 当且仅当 $a+\mathfrak p_j\in\mathfrak p_{j+1}/\mathfrak p_j$。所以 $\mathfrak q_{j+1}$ 收缩为 $\mathfrak p_{j+1}$。两次收缩不同，故 $\mathfrak q_j\subsetneq\mathfrak q_{j+1}$。从给定的 $\mathfrak q_0$ 起重复到 $j=r-1$，便得到所求的链。

不能任意指定终点。取域 $k$，令 $A=k[u]$、$B=A\times A$，并用对角同态 $a\mapsto(a,a)$。这是整的单射：任意 $(b,c)\in B$ 满足 $A$ 上的首一方程 $(T-b)(T-c)=0$，因为分别在两个分量中代入 $b,c$ 都得到零。令 $\mathfrak p_0=(0)$、$\mathfrak p_1=(u)$，并取
$$
\mathfrak q_0=(0)\times A,\qquad
\mathfrak q_1=A\times (u).
$$
它们的商环分别是整环 $A$ 和域 $A/(u)$，所以都是素理想；沿对角同态收缩，分别得到 $(0)$ 和 $(u)$。然而 $(0,1)\in\mathfrak q_0$，却不属于 $\mathfrak q_1$，所以这个指定的终点不能接在给定起点之后。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 投影到第一因子使 $a\mapsto(a,a(0))$ 为单射。以 $e_1=(1,0),e_2=(0,1)$ 为模生成元：对 $(b,c)\in A\times k$，可写为 $b e_1+c e_2$，其中 $c$ 也作为 $A$ 的常数。故 $B$ 是有限 $A$-代数。商环 $B/(A\times(0))\cong k$，所以 $\mathfrak q=A\times(0)$ 极大；对 $a\in A$，$(a,a(0))\in\mathfrak q$ 当且仅当 $a(0)=0$，也就是 $a\in(u)$。

若有素理想 $\mathfrak r\subseteq\mathfrak q$，则 $e_2\notin\mathfrak r$，而 $e_1e_2=0$，所以 $e_1\in\mathfrak r$。这使 $A\times(0)=Be_1\subseteq\mathfrak r$，故 $\mathfrak r=\mathfrak q$。特别地，$\mathfrak q$ 下没有收缩为 $(0)$ 的素理想。上升定理给定的是下方起点，如取 $\mathfrak r_0=(0)\times k$，它收缩到 $(0)$，而 $\mathfrak r_1=(u)\times k$ 是它的一个上升选择；定理并不保证从指定终点往回找得到起点。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 每个元素可写为 $b_0(t)+b_1(t)z$，由 $1,z$ 在 $A$ 上生成 $B$。$\ker f=(s)$：在 $A$ 中令 $s=0$ 得到 $k[t]$，而常数项子环 $k[t]$ 注入 $B$，因为 $B\to k[t]$ 的取值 $z\mapsto0$ 在它上面为恒等。由定理 10.7，$\dim B=\dim(A/(s))=\dim k[t]=1$，最后一个等号由一元多项式中非零素理想极大及 $(0)\subsetneq(t)$ 得到。

- 在 $(0)$ 处，局部化要使 $s$ 的像可逆，而其像为零，所以纤维环是零环，点数为零。
- 在 $(s)$ 处，剩余域是 $k(t)$。局部化把一切非零的 $k[t]$ 多项式变成单位，$s$ 的像已经为零，所以纤维环是 $k(t)[z]/(z^2)$。也可从 $k[t]$ 上的模基 $1,z$ 把系数直接扩到 $k(t)$，保留关系 $z^2=0$。
- 在 $(s,t)$ 处，剩余域是 $k$，纤维环是 $B/(t)B=k[z]/(z^2)$。

后两环中的每个素理想都含 $z$ 的类，模去它得到一个域，所以各有一个点。两环的 $z$ 都非零且平方为零，不能把这个一点纤维的坐标环当成域。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 底环是域，纤维环就是 $B$。对各因子取对应的坐标幂等元 $e_i$，它们两两乘积为零，且和为 $1$。任一素理想不能同时漏掉两个 $e_i$，否则由素性不能包含它们的积；也不可能把所有 $e_i$ 都包含，因为它是真理想。所以恰有一个 $e_i$ 留下。该素理想包含全部其他因子，从选中的因子里取一个素理想就描述了它；反过来，投影到该因子再取逆像，确实给出素理想。每个域因子有一个点，最后一个因子的每个素理想含 $T$ 的类、再模去它得到域 $k$，也只有一个点。点数共 $r+1$。

$k[T]/(T^m)$ 的基为 $1,T,\ldots,T^{m-1}$ 的类，故 $\dim_kB=r+m$。模生成元是向量空间的一组张成元，最小个数就是维数 $r+m$，所以点数上界仅在 $m=1$ 时取到。$m>1$ 时，额外维数来自同一个纤维点附近的幂零元素，并不添出新点。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 每个坐标都属于 $\mathbb F_2$，因此每个 $b\in B$ 都有 $b^2=b$，满足首一关系 $T^2-T=0$。所以对角映射整。令 $e_i$ 为只在第 $i$ 个坐标取 $1$ 的元素。任意有限和 $\sum_i c_i e_i=0$ 逐个取坐标即得每个 $c_i=0$，所以这些元素在 $k$ 上线性无关，$B$ 并非有限生成的 $k$-模。

各坐标投影 $B\to k$ 都满射，所以其核是极大理想。若 $i\ne j$，$e_i$ 在第 $j$ 个核内，却不在第 $i$ 个核内，因此这些点两两不同。它们都收缩到 $k$ 的零理想；该处纤维环就是 $B$。由定理 10.4，$B$ 的所有素理想都躺在同一底点上方，任意两个不同点都不可比。已有点存在，故 $\dim B=0$，尽管点数无穷。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** $B$ 中每条以 $\mathfrak q$ 为终点的严格链收缩后以 $\mathfrak p$ 为终点，且按定理 10.4，收缩后的相邻项不能重合。因此高度的第一个不等式成立。对另一个式子，由第九章引理 9.3，$A/\mathfrak p\to B/\mathfrak q$ 是整的单射，故定理 10.7 给出 $\dim B/\mathfrak q=\dim A/\mathfrak p$。这里是在比较 $\mathfrak q$、$\mathfrak p$ **以上**的链，不能据此声称它们**以下**的链也同样长。

练习 10.1 中 $\mathfrak q=A\times(0)$ 无更小的素理想，因此 $\operatorname{ht}_B(\mathfrak q)=0$。$\mathfrak p=(u)$ 在 $k[u]$ 中的高度为 $1$，因为 $(0)\subsetneq(u)$，且所有非零素理想都极大。于是第一个不等式严格。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** $F(X,Y)=X^2Y+XY^2=XY(X+Y)$ 在 $\mathbb F_2^2$ 的所有向量上都为零：两坐标若有零因子则为零，若都等于 $1$ 则其和为零。任一线性换元后得到的三次齐次式在 $(0,1)$ 上的值，就是原式在某个向量上的值，仍为零。而一个三次齐次式在 $(0,1)$ 的值恰是纯 $Y'^3$ 的系数，所以不存在这种纯三次项；这只针对用线性变换处理给定关系的做法。

令 $X=U+Y^3$，则反换元为 $U=X-Y^3$，是多项式环的可逆三角换元。代入并在特征 $2$ 中展开，
$$
(U+Y^3)^2 Y+(U+Y^3)Y^2
=Y^7+Y^5+UY^2+U^2Y.
$$
这是系数在 $k[U]$ 中的首一七次式。因而 $A$ 同构于以它取商的 $k[U][Y]$。按此首一式相除，每个元素可唯一写成关于 $Y$ 的六次以下多项式；任何非零倍数的次数都至少为七，保证了唯一性。于是 $k[U]$ 单射到 $A$，而 $1,Y,\ldots,Y^6$ 的类给出秩七的模基。由定理 11.7，$\dim A=1$。秩七说的是这一次参数选择得到的模大小，不是维数七。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** 若 $P(U)\in k[U]$ 非零且首项为 $cU^n$，则 $P(t+t^{-1})$ 的最高 Laurent 幂是 $ct^n$。它来自 $(t+t^{-1})^n$ 中取 $n$ 个 $t$ 的那一项，较低次数的项不含 $t^n$，所以不能抵消，故 $u$ 超越于 $k$。

因为 $t^2-ut+1=0$，$t$ 整于 $k[u]$；又因 $t^{-1}=u-t$，有 $A=k[u][t]$。于是 $1,t$ 就在 $k[u]$ 上生成 $A$，定理 11.7 给出 $\dim A=1$。如果 $A$ 整于 $k[t]$，则 $t^{-1}$ 满足首一关系
$$
(t^{-1})^h+\sum_{j=0}^{h-1}p_j(t)(t^{-1})^j=0,\qquad p_j\in k[t].
$$
乘以 $t^h$，得到多项式等式 $1+\sum_{j=0}^{h-1}p_j(t)t^{h-j}=0$；令 $t=0$ 矛盾。因此 $A$ 不整于 $k[t]$，从而不是有限 $k[t]$-模。诺特正规化只要求存在合适的多项式子环，不保证任意一组代数无关元素都适用。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** 令 $s=x+y$。将 $x$ 置零给出 $A\to k[y,z]$，在 $k[s,z]$ 上把 $s,z$ 送成两个不定元 $y,z$，因此 $s,z$ 代数无关。由于 $y=s-x$，$A=k[s,z][x]$，且 $x^2-sx=-xy=0$。所以 $1,x$ 在 $k[s,z]$ 上生成 $A$，这是一个正规化，由定理 11.7 得 $\dim A=2$。

设 $\mathfrak p\subseteq A$ 为素理想。若 $x\notin\mathfrak p$，由 $xy=xz=0$ 得 $y,z\in\mathfrak p$；若 $x\in\mathfrak p$，它包含 $(x)$。两个候选 $(x)$ 与 $(y,z)$ 都是素理想，因为各商分别同构于 $k[y,z]$ 与 $k[x]$。它们互不包含：$x$ 在 $k[x]$ 中非零，$y$ 在 $k[y,z]$ 中也非零。每个素理想包含两者中的至少一个，所以它们恰是全部极小素理想。商环的维数分别为 $2$ 与 $1$，因此同一仿射概形的两个不可约分支可以有不同的维数。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 令 $d=\dim A$。$A/I$ 的每条严格素理想链都对应于 $A$ 中一条同长的严格链 $\mathfrak q_0\subsetneq\cdots\subsetneq\mathfrak q_r$，其中每个 $\mathfrak q_i$ 含 $I$。由于 $I\ne0$，$\mathfrak q_0\ne(0)$，而整环 $A$ 的零理想是素理想，故可在此链前面添一项 $(0)$，得到长度 $r+1$ 的链。由 $r+1\le d$ 取上确界，便得所求。此论证不依赖 $I$ 自己是否为素理想。

在 $A=k[x,y,z]$ 中取 $I=(x,y)$，商环为 $k[z]$，维数由三降到一。对于练习 11.3 的非整环，$(x)$ 是非零真理想，因为向 $k[x]$ 投影后 $x$ 不为零、向 $k[y,z]$ 投影后它为零。商环 $A/(x)\cong k[y,z]$ 的维数为二，与 $A$ 相同。这里 $(0)$ 不是素理想，不能在所有商环的链前面添上这一项。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 令 $L=A/\mathfrak m$。它既是域，也是有限生成的 $k$-代数。定理 11.2 给出多项式子环 $R=k[z_1,\ldots,z_d]$，使 $L$ 有限于 $R$，故整于 $R$。在整的同态 $R\hookrightarrow L$ 中，$(0)$ 是 $L$ 的极大理想，由第九章命题 9.4，其收缩 $(0)$ 是 $R$ 的极大理想。这要求 $R$ 为域。如果 $d>0$，则 $(z_1)$ 是一个非零真理想，因为模去它仍得到非零多项式环。故 $d=0$，$R=k$，$L$ 是有限 $k$-模，也就是有限域扩张。

若 $k$ 代数闭，则 $L$ 中任何元素的最小多项式都在 $k$ 上分裂且不可约，所以为一次；因此结构映射 $k\to L$ 是同构。商映射 $A\to L\cong k$ 给出核为 $\mathfrak m$ 的 $k$-值点。反过来，$k$-代数同态 $A\to k$ 在常数域上为恒等，因而满射、核极大。若取 $k=\mathbb R$、$A=\mathbb R[t]$，$(t^2+1)$ 是极大理想，因为 $t^2+1$ 无实根，为不可约二次式。若有一个实值点的核为它，令 $a$ 为 $t$ 的像就会有 $a^2+1=0$，矛盾。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 解答。** 一个环元素消去整个直和，当且仅当它分别消去两项，故 $\operatorname{Ann}_A M=(x)\cap(y)$。若 $f\in(x)\cap(y)$，写 $f=yg$，模 $(x)$ 得 $y\bar g=0$ 于整环 $k[y]$，故 $\bar g=0$，即 $g$ 能被 $x$ 整除。反向，$(xy)$ 的元素都在两个理想内，因此湮灭理想是 $(xy)$，支撑为 $V_A(xy)=V_A(x)\cup V_A(y)$。

在 $\mathfrak p$ 处，第一项的纤维是 $\kappa(\mathfrak p)/(x)\kappa(\mathfrak p)$：若 $x\in\mathfrak p$，其像为零，得到一维；若 $x\notin\mathfrak p$，其像是单位，得到零维。第二项对 $y$ 同理。有限直和的取纤维逐项进行，因此 $\mu=0$ 在两坐标都不在 $\mathfrak p$ 内时取到，$\mu=1$ 在恰有一个在 $\mathfrak p$ 内时取到，$\mu=2$ 在二者都在 $\mathfrak p$ 内时取到，最后一种只可能是 $(x,y)$。该点的局部化模非零，却被 $xy$ 消去。$xy$ 在局部整环 $A_{(x,y)}$ 中仍非零，而非零自由模中任何非零标量都不能消去一个基向量。因此 $M_{(x,y)}$ 不自由。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 解答。** 这个矩阵有两个输出坐标，二阶子式为 $x^2$，一阶子式生成 $(x,y)$。命题 12.6 给出
$$
U_0=D_A(x^2)=D_A(x),\qquad U_1=D_A(x)\cup D_A(y).
$$
支撑是零维纤维的开集的补，即 $V_A(x)$。它并没有区分 $x$ 作用为零还是有一个更厚的幂零层。

在 $A_y$ 上交换两列，可写成
$$
\begin{pmatrix}y&x\\x&0\end{pmatrix}.
$$
左上角可逆。先把第一行除以 $y$，再从第二行减去 $x$ 倍新的第一行，最后用第一列消去右上的 $x/y$。所得对角项是 $1$ 和 $-x^2/y$，因此余核同构于 $A_y/(x^2)A_y$。在这个商模中 $x$ 的平方作用为零，而 $x$ 的作用不为零：它把 $1$ 的类送到 $x$ 的类，后者若为零，则在整环 $A_y$ 里由 $x=x^2g$ 可约去 $x$，使 $x$ 可逆。这与 $A_y/(x)A_y\cong k[y,y^{-1}]\ne0$ 矛盾。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 解答。** 乘积 $(a+I,b+J)\mapsto ab+(I+J)$ 不依赖代表，且满足 $A$-平衡关系，于是诱导张量积到 $A/(I+J)$ 的线性映射。反向令 $c+(I+J)\mapsto(c+I)\otimes(1+J)$：当 $c\in I$，第一因子为零；当 $c\in J$，把 $c$ 移到第二因子也得零，故反向良定义。两向在纯张量和商元上复合为恒等。由命题 12.4，循环模 $A/I$ 和 $A/J$ 的支撑分别为 $V_A(I),V_A(J)$，故
$$
V_A(I+J)=V_A(I)\cap V_A(J).
$$

在 $k[t]$ 中，$(t^2)+(t^3)=(t^2)$，第一次张量积是 $k[t]/(t^2)$，支撑为单点 $(t)$，仍有非零的平方零元。另一方面，$t^2-(t+1)(t-1)=1$，所以 $(t^2)+(t-1)=A$，第二次张量积为零；对应两个支撑没有交点。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 解答。** 选 $M_{\mathfrak p}$ 的 $r$ 个生成元，得短正合列
$$
0\longrightarrow N\longrightarrow A_{\mathfrak p}^{\,r}\longrightarrow M_{\mathfrak p}\longrightarrow0 .
$$
$K$ 也是 $A_{\mathfrak p}$ 的分式域。局部化到 $K$ 后，右端映射为 $K^r\to K\otimes_A M$ 的满射。它的两端维数都是 $r$，故是同构，由局部化正合性得 $K\otimes_{A_{\mathfrak p}}N=0$。因此 $N$ 的每个元素都被某个非零分母消去。但 $N$ 嵌在整环上的自由模中，非零标量不能消去非零向量，所以 $N=0$。于是原满射是同构，且 $r=0$ 时结论同样成立。

在 $A=k[E]/(E^2)$ 中，令 $e$ 为 $E$ 的类。每个素理想都含 $e$，而 $A/(e)\cong k$，故全谱只有一个点 $\mathfrak m=(e)$。在此点 $M=A/(e)$ 的纤维是一维，$\mu$ 恒为一。这个局部环就是 $A$ 本身，因为 $a+be$ 在 $a\ne0$ 时以 $a^{-1}-a^{-2}be$ 为逆元。$M$ 被非零元素 $e$ 消去，因此不可能是非零自由 $A$-模。故只知纤维维数恒定不足以判断局部自由。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 解答。** $M$ 由 $1+J$ 生成。“取最终值”在逐坐标运算下为环同态，再取 $T=0$ 后满射到 $k$，故 $\mathfrak p_\infty$ 极大；各 $\mathfrak p_i$ 也一样。对 $j\in J$，取有限集 $S$ 包含它的所有非零坐标。令 $e_S$ 在 $S$ 上等于 $1$，其余坐标等于 $0$。则 $(1-e_S)j=0$，且 $1-e_S$ 的最终值为 $1$，不属于 $\mathfrak p_\infty$。所以 $J_{\mathfrak p_\infty}=0$，把商模局部化得到 $M_{\mathfrak p_\infty}\cong A_{\mathfrak p_\infty}$。

对单点幂等元 $e_{\{i\}}$，把它变成单位等价于使它等于 $1$；此后所有第 $i$ 项为零的元素都被杀掉，因为它们本来被 $e_{\{i\}}$ 消去。而投影到第 $i$ 项的同态已经把这个幂等元变为 $1$。故 $A_{e_{\{i\}}}\cong k[T]$，再到 $\mathfrak p_i$ 处局部化得到 $A_{\mathfrak p_i}\cong k[T]_{(T)}$。$J$ 在第 $i$ 项的投影恰为 $(T)$：任一个 $T$ 的倍数都可放在单独的第 $i$ 项，其余坐标取零。因此 $M_{\mathfrak p_i}\cong k[T]_{(T)}/(T)$，它非零且被非零元素 $T$ 消去，不是自由模。

任取 $f\notin\mathfrak p_\infty$，它最终恒定为某个 $c(T)$，其中 $c(0)\ne0$。对所有充分大的 $i$，$f$ 的第 $i$ 项同样取 $c(T)$，故 $f\notin\mathfrak p_i$。因此每个包含 $\mathfrak p_\infty$ 的主开集都包含非自由点。若 $M$ 有限呈示，定理 12.8 会从 $M_{\mathfrak p_\infty}$ 自由推出某个全由自由点组成的主开邻域，矛盾。故此有限生成模并非有限呈示。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 解答。** 指定的代入满足 $t^6-t^6=0$，得到 $A\to k[t]$。按首一式 $Y^2-X^3$ 对 $Y$ 相除，任一类有代表元 $g(X)+Yh(X)$。若其像 $g(t^2)+t^3h(t^2)$ 为零，偶次项与奇次项各自为零。于是 $g=h=0$，这个同态单射，所以 $A$ 是整环。因而 $(Y^2-X^3)$ 是素理想，其非零生成元不可约：若等于两个因子的乘积，其中之一属于该理想，约去生成元就得另一个是单位。定理 13.6 给出原点局部维数一。两个形式偏导在原点都为零，故切空间为 $k^2$，余切维数为二，原点不正则。

若 $t=c\varepsilon$，则 $t^2=t^3=0$。由这一族参数得到的切向量只有 $(u,v)=(0,0)$，不是全部。比如给出 $X\mapsto\varepsilon,Y\mapsto0$ 时，$Y^2-X^3$ 的像仍为零，这确实定义了一个非零切向量。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 解答。** 写 $x,y$ 为 $X,Y$ 的像。$xy=0$ 使每个素理想至少包含 $(x),(y)$ 中的一个。一条素理想链的首项既然包含其中一个，后续各项也包含它，因而可在对应商环 $k[y]$ 或 $k[x]$ 中比较长度。每个商环的维数是一，所以 $\dim A\le1$。链 $(y)\subsetneq(x,y)$ 证明原点处的局部维数达到一。

在 $(a,0)$ 处，$x$ 可逆而 $xy=0$，故局部化后 $y=0$。$A_x$ 同构于 $k[x,x^{-1}]$，在该点再局部化得到 $k[x]_{(x-a)}$；它有 $(0)\subsetneq(x-a)$ 这一条长度一的链，局部维数也是一。方程的梯度为 $(Y,X)$：在原点两项为零，切空间是整个 $k^2$，原点不正则；在 $(a,0)$ 梯度为 $(0,a)$，切空间为 $v=0$ 的一维空间，点正则。原点的切空间不是两坐标轴的并，例如 $(1,1)$ 是切向量却不在这两条轴上。两坐标轴来自原方程的二阶项，不应当被用成线性关系。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 解答。** 令 $X\mapsto a+u\varepsilon$、$Y\mapsto a^2+v\varepsilon$。在 $\varepsilon^2=0$ 的环中，
$$
(a+u\varepsilon)^2=a^2+2au\varepsilon .
$$
因此全部切向量为 $(u,2au)$，其中 $u\in k$ 任取。写 $x,y$ 为商中的像，原点平移后的极大理想由 $x-a,y-a^2$ 生成。但在 $A$ 中有
$$
y-a^2=x^2-a^2=(x-a)(x+a),
$$
故其实由 $x-a$ 一项生成，在局部环中仍如此。它不为零：消去关系中的 $Y$ 给出 $A\cong k[x]$，局部化到 $(x-a)$ 不会杀掉非零的 $x-a$。于是这是一元的最小生成组。

当特征不为 $2$，切空间是斜率 $2a$ 的线，$a=0$ 时斜率为零；特征为 $2$ 时，所有点都有条件 $v=0$，因为交叉项 $2au$ 就是零。后一情形不表示极大理想消失，仍保留独立的一阶方向 $u$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 解答。** 三个定义式的线性部分依次为 $Z$、$0$、$0$，由命题 13.3，余切空间以 $X,Y$ 的一阶类为基，维数为二。关系 $y^2=0$ 说明 $y$ 的类平方为零。令 $X=Z=0$，得到到 $k[Y]/(Y^2)$ 的满射，$y$ 的像非零，所以原环中的 $y$ 也非零。它在原点的局部化仍非零，因为其在余切空间中的类非零。

模去 $(y)$ 后只剩关系 $Z-X^2$，商环同构于 $k[X]$，是约化环。因此所有幂零元都在 $(y)$ 内，且 $(y)$ 的每个元素都平方为零，故幂零根恰是 $(y)$。每个素理想都包含这个根；取商前后的素理想与包含关系对应，原点局部维数因此不变，都是一。但约化后原点的局部环为 $k[X]_{(X)}$，极大理想由 $X$ 生成，$X$ 的类不在 $(X^2)$ 内（否则约去 $X$ 就会使它成为单位），所以余切空间维数为一。由此可见，素理想链不记录这里的幂零层，余切空间却记录了它的一阶成分。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 解答。** 先说明 $s$ 在 $k$ 中不是 $p$ 次幂。如果 $s=(f(s)/g(s))^p$，其中 $f,g$ 为非零多项式，则在 $f^p=sg^p$ 里比较因子 $s$ 的重数，左边是 $p$ 的倍数，右边模 $p$ 余 $1$，矛盾。令 $\alpha$ 为 $T^p-s$ 在一个代数闭包中的根。特征为 $p$，故 $T^p-s=(T-\alpha)^p$ 在该闭包中成立。如果 $T^p-s$ 在 $k[T]$ 有次数 $1\le d<p$ 的首一因子，这个因子在闭包中只能是 $(T-\alpha)^d$。其 $T^{d-1}$ 的系数 $-d\alpha$ 属于 $k$，而 $d$ 在 $k$ 中非零，所以 $\alpha\in k$，矛盾。于是多项式不可约，$A$ 是域。

域的唯一素理想为零，局部环是域本身，维数和余切维数均为零，所以正则。形式偏导为 $pT^{p-1}=0$。但是这个点的剩余域 $A$ 不等于 $k$，它不是 $k$-值点。置 $L=A$，用 $\alpha$ 表示 $T$ 在 $L$ 中的类，有
$$
L\otimes_k A\cong L[T]/(T^p-s)=L[T]/((T-\alpha)^p)\cong L[U]/(U^p).
$$
这个环每个素理想都含 $U$ 的类，模去它得到域，所以只有一个点。环局部且维数为零，极大理想的一阶商由非零的 $U$ 类张成，维数一（因为 $p\ge2$，关系中没有一次项）。所以扩标量后的局部环不正则。定理 13.6 针对的是不可约**平面曲线的有理点**；这里原环的点不满足有理点假设，而且扩标量后多项式变成了重复因子，不能套用它的维数结论。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 解答。** 先对 $A[t]$ 用命题 14.3，微分模是自由模 $A[t]\,dt$。再把 $t$ 变成单位，命题 14.6 给出 $\Omega_{B/A}=B\,dt$。当 $m>0$，按 Leibniz 法则归纳得 $d(t^m)=mt^{m-1}dt$，$m=0$ 时 $d1=0$。当 $m<0$，记 $h=-m>0$，由 $t^h t^{-h}=1$ 得
$$
0=t^h d(t^{-h})+h t^{-1}dt,
\qquad d(t^{-h})=-h t^{-h-1}dt.
$$
所以同一个公式适用于一切整数指数。系数 $m$ 表示 $m\cdot1_A$ 在 $B$ 中的像；若特征为 $p>0$ 且 $p\mid m$，则这个系数为零，指数 $m$ 本身却不因此改写。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 解答。** 由定理 14.4，唯一的微分生成元是 $dt$，关系是 $nt^{n-1}dt=0$。若 $n\cdot1_k=0$，关系已为零，故 $\Omega_{B/k}=B\,dt$。商环的向量空间基是 $1,t,\ldots,t^{n-1}$，所以微分模在 $k$ 上有 $n$ 维。若 $n\cdot1_k\ne0$，它在域中可逆，从而 $\Omega_{B/k}\cong (B/(t^{n-1}))\,dt$，维数为 $n-1$。由于 $t$ 幂零，所有素理想都含 $(t)$，而 $B/(t)$ 是域，因此只有这一个点。两种情形对它取纤维都把 $t$ 送成零；因 $n\ge2$，关系里有正次幂 $t^{n-1}$，不对剩余的 $dt$ 加条件。所以两种纤维都为一维。这也说明只看纤维维数不能恢复原微分模。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 解答。** 定理 14.4 给出
$$
\Omega_{B/k}=(B\,dx\oplus B\,dy)/\langle y\,dx+x\,dy\rangle .
$$
令 $\omega=x\,dy=-y\,dx$。则 $y\omega=xy\,dy=0$，$x\omega=-xy\,dx=0$。若 $\omega=0$，就有某个 $c\in B$ 使得 $(0,x)=c(y,x)$，即 $cy=0$、$(c-1)x=0$。在 $B/(x)=k[y]$ 中，第一条等式迫使 $c$ 的像为零，故 $c\in(x)$。在 $B/(y)=k[x]$ 中，第二条迫使 $c-1\in(y)$。相减得到 $1\in(x,y)$，而模去 $(x,y)$ 得到域 $k$，矛盾。所以 $\omega\ne0$。

在 $D_B(x)$ 上，$x$ 成为单位且仍消去 $\omega$，所以 $\omega$ 的限制为零；$D_B(y)$ 上同样。更具体地，在 $B_x$ 中 $xy=0$ 迫使 $y=0$，微分关系又迫使 $dy=0$；在 $B_y$ 中则有 $x=0$、$dx=0$。这个非零一阶数据在两条轴离开交点的地方都看不见。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 解答。** 写 $t$ 为 $T$ 的类。因形式微分 $d(T^p-s)=pT^{p-1}dT=0$，定理 14.4 给出 $\Omega_{L/k}=L\,dt$，在 $L$ 上为一维。另一方面，$L$ 是域，极大理想为零，所以它的 $\mathfrak m/\mathfrak m^2$ 是零。这里并不违反命题 14.7，因为 $L$ 的唯一点的剩余域是 $L$，不是 $k$；$\Omega_{L/k}$ 在计算相对于 $k$ 的导子。

对 $E=K[T]/(G)$，不可约性使它成为域。微分模的呈示是 $(E/(G'(u)))\,du$，若 $G'(u)\ne0$，它在域 $E$ 中为单位，所以该商为零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 解答。** 对任意 $A$-导子 $D:B\to M$，由 $e^2=e$ 有 $(1-2e)D(e)=0$。而 $(1-2e)^2=1-4e+4e^2=1$，所以 $1-2e$ 是单位，得 $D(e)=0$。这个计算在特征 $2$ 中仍成立。也有 $D(1-e)=0$。因此
$$
D(eb)=eD(b),\qquad D((1-e)b)=(1-e)D(b).
$$
任意 $B$-模分解为 $eM\oplus(1-e)M$：每个元素的两部分相加恢复原元，交为零，因为 $e(1-e)=0$。第一部分只受 $B_1$ 作用，第二部分只受 $B_2$ 作用。由公式，$D$ 的两部分分别是 $B_1$ 到 $eM$、$B_2$ 到 $(1-e)M$ 的导子，且消去 $A$ 的作用：例如 $A$ 在第一分量中的像可写成 $e$ 乘 $A$ 在 $B$ 中的像，所以其导数为零。反向将任意这样的一对导子逐分量相加，就得到 $B$ 上的 $A$-导子，因为跨分量乘积为零。由两边的通用性质，对应的模是 $\Omega_{B_1/A}\times\Omega_{B_2/A}$，其中通用导子逐分量作用。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**练习 15.1 解答。** 令 $F=X-Y^2$。$I/I^2$ 作为 $B$-模由 $F+I^2$ 自由生成：每个元素有代表 $hF$，而若 $hF\in I^2=(F^2)$，在整环 $P$ 中约去 $F\ne0$ 得 $h\in I$。故可将余法映射写成
$$
B\longrightarrow B\,dX\oplus B\,dY,\qquad 1\longmapsto dX-2y\,dY.
$$
取 $dX$ 的系数就是线性左逆，不依赖 $2$ 是否可逆。由定理 15.3，余核是 $\Omega_{B/k}$，在其中 $dY$ 的像作为自由生成元，$dX$ 的像等于 $2y\,dy$。直接核对时，消去 $X$ 得 $B\cong k[y]$，其中 $x=y^2$。多项式环的微分模自由生成于 $dy$，且 $d(y^2)=2y\,dy$，与呈示一致。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**练习 15.2 解答。** 由定理 14.4，
$$
\Omega_{B/\mathbb Z}\cong(B/(2t))\,dt,\qquad t=T\bmod(T^2-2).
$$
底环改成 $\mathbb F_p$ 后，$B'=\mathbb F_p[T]/(T^2-2)$，其中整数系数取模 $p$。命题 15.1 和张量保余核给出 $\Omega_{B'/\mathbb F_p}\cong (B'/(2t))\,dt$。若 $p=2$，$2t=0$，所以 $B'=\mathbb F_2[t]/(t^2)$，微分模是 $B'\,dt$，在 $\mathbb F_2$ 上有两维。若 $p$ 为奇素数，$2$ 可逆，而 $t^2=2$ 使 $t^{-1}=t/2$，于是 $2t$ 可逆、微分模为零。这个论证只用环内等式与单位，不需要判断多项式是不可约还是分裂。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**练习 15.3 解答。** $T^p$ 的形式微分为零，所以 $\Omega_{B/k}=B\,dt$，其中 $t$ 为 $T$ 的类。$C/J=k[u]/(u^p)$，指定的 $t$ 的像确实满足 $t^p=0$。在 $C$ 中，任意代表形如 $u+c u^p$（$c\in k$），其 $p$ 次幂为
$$
(u+c u^p)^p=u^p+c^p u^{p^2}=u^p\ne0.
$$
第一步用特征 $p$ 的二项展开，第二步用 $p^2\ge p+1$。所以不可能提升。余法模中 $T^p+(T^{2p})$ 是非零类，但 $\partial$ 把它送到 $d(T^p)=0$，所以映射甚至不单射，不能有左逆。这说明“$\Omega_{B/k}$ 自由”没有检查关系微分的核，不能代替提升判据。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**练习 15.4 解答。** 记变量在 $B$ 中的像为 $x,y,z$。按顺序用 $X,Z$ 两列，Jacobian 方阵是
$$
\begin{pmatrix}z&x\\-1&0\end{pmatrix},
$$
行列式为 $x$。由 $xz=1$，它是单位。微分模的关系为 $z\,dx+x\,dz=0$ 和 $2y\,dy-dx=0$。后式消去 $dx$，前式再用 $x$ 的逆消去 $dz$，没有留下其他关系。具体地，将 $dy\mapsto1$、$dx\mapsto2y$、$dz\mapsto-2yx^{-1}z$ 给出从微分模到 $B$ 的映射，与 $1\mapsto dy$ 互逆。因此 $\Omega_{B/A}\cong B\,dy$。

固定 $Y$ 的代表，也就是固定它的校正量。在定理 15.5 的线性系统中，剩余的两个变量由这块可逆子式唯一解出。直接消元也给出相同事实：固定 $Y$ 的任何代表 $y'$ 后，必须令 $x'=(y')^2$，且 $y'$ 模 $J$ 已是单位（其平方有逆），所以 $y'$ 本身为单位。于是 $z'=(y')^{-2}$ 是唯一能使 $x'z'=1$ 的值，且两值模 $J$ 都与原映射相符。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**练习 15.5 解答。** 在 $B$ 中 $t^m=u$ 是单位，所以 $t$ 也是单位，逆元可取 $u^{-1}t^{m-1}$。导数 $mt^{m-1}$ 为单位，因此推论 15.6 中 $r=n=1$ 的情形适用：对平方零理想，每个模理想映射具有唯一提升。若 $J^N=0$，则从 $C/J$ 依次提到 $C/J^2,\ldots,C/J^N=C$；每一步的核平方为零，故各层存在唯一提升，最后的提升也唯一。

反例取 $C=k[\varepsilon]/(\varepsilon^2)$、$J=(\varepsilon)$，令模 $J$ 的映射 $T\mapsto1$。每个 $1+c\varepsilon$ 都是合法的提升值：由二项展开和 $\varepsilon^2=0$ 得 $(1+c\varepsilon)^p=1+pc\varepsilon=1$。取 $c=0$ 与 $c=1$ 已得到两个不同提升。此处 $m=p$ 的像为零，导数 $p t^{p-1}$ 也是零，所以可逆子式条件不成立。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 记 $\mathfrak m=(x,y)R$。有理想等式 $(x^2,xy)=x\mathfrak m$，所以 $x\notin x\mathfrak m$，且 $\operatorname{ann}_R(\bar x)=\mathfrak m$：在整域 $R$ 中，$rx\in x\mathfrak m$ 等价于 $r\in\mathfrak m$。还有 $\operatorname{ann}_R(\bar y)=(x)$。事实上若 $ry\in x\mathfrak m$，模 $(x)$ 后，在整域 $k[y]_{(y)}$ 中用 $y\ne0$ 得 $r\in(x)$；反向由 $xy=0$ 于 $M$ 中成立。

子模 $R\bar x\cong k$，而 $M/R\bar x\cong R/(x)$，故定理 16.1 证明中的短正合列包含关系将全部关联素理想限制在 $\mathfrak m$ 和 $(x)$。两者已有见证，故 $\operatorname{Ass}_R M=\{(x),\mathfrak m\}$。极大理想关联，因此深度为 $0$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** $x$ 在整域 $R$ 上乘法单射，$y$ 在 $R/(x)=k[y]_{(y)}$ 上乘法单射；再取商得到 $k$，不能继续添项。故 $\operatorname{depth}_R R=2$。对 $R/(x)$ 本身，单独取 $y$ 即给同样的末商，所以其深度为 $1$。

对任一自由分解 $F_\bullet\to k$ 和有限组 $R$-模 $M_i$，逐阶有 $\operatorname{Hom}_R(F_j,\bigoplus_i M_i)\cong\bigoplus_i\operatorname{Hom}_R(F_j,M_i)$，且同构与上同调微分相容。有限直和逐项取核和像，因此 $\operatorname{Ext}^j_R(k,\bigoplus_i M_i)\cong\bigoplus_i\operatorname{Ext}^j_R(k,M_i)$。第一次非零的阶恰是各项第一次非零阶的最小值。定理 16.4 遂给 $\operatorname{depth}_R(R\oplus R/(x))=1$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 若 $\operatorname{ann}_R(v)=\mathfrak q\subseteq\mathfrak p$，则 $v/1\ne0$ 于 $M_{\mathfrak p}$，因为任何杀掉 $v$ 的元素均在 $\mathfrak p$。若 $a/s$ 杀掉 $v/1$，存在 $u\notin\mathfrak p$ 使 $uav=0$；由 $\mathfrak q$ 为素理想且 $u\notin\mathfrak q$，得 $a\in\mathfrak q$。反向显然，所以局部零化子是 $\mathfrak qR_{\mathfrak p}$。

反之，设局部有非零元素 $v/s$，其零化子为素理想 $\mathfrak qR_{\mathfrak p}$，其中 $\mathfrak q$ 为收缩。设 $a_1,\ldots,a_b$ 生成 $\mathfrak q$。各 $a_jv$ 局部为零，故存在 $u_j\notin\mathfrak p$ 使 $u_ja_jv=0$。取 $v'=(\prod_j u_j)v$，则 $v'/1$ 与 $v/s$ 相差局部单位，仍非零且有同一个局部零化子。$\mathfrak q$ 杀掉 $v'$；若一个 $a\in R$ 杀掉 $v'$，必有 $a/1\in\mathfrak qR_{\mathfrak p}$，故 $a\in\mathfrak q$。于是 $\operatorname{ann}_R(v')=\mathfrak q$，证明反向。若 $M_{\mathfrak p}=0$，第一段说明右边不能含任何一项。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** $x,y$ 的类都非零，而 $xy=0$，所以二者各自是零因子。限制到两条坐标轴给单射
$$
A\longrightarrow k[[x]]\oplus k[[y]],\qquad
[f]\longmapsto \bigl(f(x,0),f(0,y)\bigr).
$$
其核为零，因为同时不含纯 $x$ 项、纯 $y$ 项及常数项的级数恰是 $xy$ 的倍数。$x+y$ 的像为 $(x,y)$，逐坐标乘非零的幂级数变量均是单射，故 $x+y$ 在 $A$ 上正则。

再令 $y=-x$ 得 $A/(x+y)\cong k[[x]]/(x^2)$。其 $x$ 类非零，且被像极大理想 $(x)$ 杀死，故这个商深度为 $0$。正则序列 $(x+y)$ 不能继续，原深度为 $1$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 设 $B=k[x,y]_{(x,y)}$。取模 $z^2$ 后，$R$ 的每个待反演分母都可写成 $a+bz$，其中 $a$ 在 $B$ 中为单位，其逆等于 $a^{-1}-a^{-2}bz$。故 $M\cong B[z]/(z^2)$，作为 $B$-模有基 $1,z$。由 $B$ 为整域，$x$ 在 $M$ 上乘法单射；模 $x$ 后两个基向量的系数环为 $k[y]_{(y)}$，所以 $y$ 仍乘法单射。双重商为 $k[z]/(z^2)$，$z$ 是非零且被极大理想杀掉的元素，故不能再添项。于是 $(x,y)$ 为最大长度的正则序列，$\operatorname{depth}_R M=2$。

支撑是 $V(z^2)=V(z)$，与 $\operatorname{Spec}B$ 对应，维数为 $2$。原模上 $z$ 非零且 $z^2=0$，故 $z$ 不是正则元素；但深度 $0$ 意味着极大理想内的**每个**元素都不能作正则序列的第一项，而这里 $x$ 已经可以。二者不矛盾。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** $x^3$ 在整环 $k[x,y]$ 中非零，其乘法单射。商 $k[x,y]/(x^3)$ 作为 $k[y]$-模自由，基为 $1,x,x^2$；乘 $y^2$ 在每一个系数上单射。因此题给两条关系是正则序列。再取模 $y^2$ 后，单项式 $x^iy^j$（$0\le i\le2,\ 0\le j\le1$）形成 $k$-基，按总次数排列得到
$$
H_A(t)=(1+t+t^2)(1+t)=1+2t+2t^2+t^3.
$$
按命题 17.1，前 $q$ 层的维数累加；$q=1,2,3,4$ 时依次为 $1,3,5,6$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** $x^2$ 在整环中正则，模 $x^2$ 后的环以 $1,x$ 为 $k[y,z]$-自由基，故 $y^3$ 仍正则。于是 $d=3-2=1$，重数为 $2\cdot3=6$。Hilbert 级数为
$$
H_A(t)=\frac{(1+t)(1+t+t^2)}{1-t}
=\frac{1+2t+2t^2+t^3}{1-t}.
$$
对 $q\ge4$，所有四项都进入 (17.2)。它们分别贡献 $q,2(q-1),2(q-2),q-3$，故 $L_R(q)=6q-9$。也可直接按 $x^i y^j z^h$ 中 $(i,j)$ 的六种选择分别计数，$h$ 从 $0$ 到 $q-1-i-j$，总数一致。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 最低非零齐次项依次是 $y^2,xy,y^3$。所以由命题 17.5，相伴分次环依次为 $k[x,y]/(y^2)$、$k[x,y]/(xy)$、$k[x,y]/(y^3)$。三者的最终截断长度都一次增长，最高次系数依次为 $2,2,3$。由 (17.2)，对最低次数 $s$，长度实际为 $sq-s(s-1)/2$（$q\ge s$）。

前两者重数同为 $2$，但局部分支不同。对 $y^2-x^3$，用 $x=u^2,y=u^3$ 把坐标环嵌进 $k[u]$：模关系后每项可唯一写成 $a(x)+yb(x)$，映射下前一部分只有偶次项，后一部分只有不小于 $3$ 的奇次项，所以没有非零元落入核。坐标环为整域，局部化后仍只有一个极小素理想。对 $xy$，两条轴分别给两个不同的极小素理想 $(x),(y)$；两者都通过原点，局部化后均保留。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 单项式中，$x$ 的次数达到 $2$ 或同时含 $x,y$ 即归零。余下 $1,x,y,y^2,\ldots$ 构成 $k$-基。因此 $H_A(t)=(1-t)^{-1}+t$，且 $q\ge2$ 时，小于 $q$ 次的 $y$ 幂有 $q$ 项，加上 $x$ 给 $L_R(q)=q+1$。若把 $x^2,xy$ 错当成正则序列，会计算出 $(1-t^2)^2/(1-t)^2=(1+t)^2$，错误地预言维数为 $0$，且 $q\ge3$ 后长度恒为 $4$。实际在 $k[x,y]/(x^2)$ 中，$x$ 非零却被 $xy$ 杀掉，因为 $x(xy)=x^2y=0$，所以第二条关系对应的乘法不是单射。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** $x+y$ 在 $k[x,y,z]$ 中非零且正则，模它可消去 $x$，得到 $k[y,z]$。$y^2-z^2$ 是此整环中的非零多项式，不论特征为何，均正则。遂由 (17.1)
$$
H_A(t)=\frac{(1-t)(1-t^2)}{(1-t)^3}=\frac{1+t}{1-t},
\qquad d=1,\quad e=2.
$$
零次维数为 $1$，每个正次维数为 $2$，所以 $L_R(q)=1+2(q-1)=2q-1$ 对一切 $q\ge1$ 成立。若特征为 $2$，第二条关系事实上是 $(y-z)^2$，并没有两个不同的线性分支；重数计算并不需要这样的分支假设。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1 题解。** 最低次非零项为 $x^2$，故关联分次环为 $k[x,y]/(x^2)$。零次只有 $1$，每个正次数 $j$ 有两项 $y^j,xy^{j-1}$，其余单项式含 $x^2$ 而为零。所以第零层维数为一，所有正层维数为二。$A/\mathfrak m^{N+1}$ 由从 $0$ 到 $N$ 的这些层过滤，维数相加得 $1+2N$，包含 $N=0$ 的情况。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 题解。** 两个方程都不含线性项，故两曲线的余切空间均由 $x,y$ 的一次类生成且无一次关系，维数二。第一个切锥是 $k[x,y]/(xy)$；因为 $(xy)=(x)\cap(y)$，商约化，支撑是两条不同坐标轴。第二个切锥是 $k[x,y]/(x^2)$，类 $\bar x\ne0$ 但 $\bar x^2=0$，所以不约化；其约化环为 $k[y]$，支撑只有 $x=0$ 一条轴。二者的区别正是两个不同切向与一个加倍切向的差别。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3 题解。** 令 $B=k[y,z]_{(y,z)}/(y^2+z^2)$。将 $(x,y,z)$ 送到 $(-y^2,y,z)$ 得 $A\to B$：两个展示关系在 $B$ 内均为零，且原点非零的分母变为局部单位。反方向送 $B$ 的 $y,z$ 到 $A$ 中同名类，因 $x=-y^2=z^2$，得 $y^2+z^2=0$，所以良定义。两个映射在生成元上互逆，并交换两个极大理想，因而交换它们的所有幂。对 $B$ 的齐次主关系用命题 18.3 得 $\operatorname{gr}_{\mathfrak m} A\cong k[y,z]/(y^2+z^2)$。原三变量分次环中，$x$ 的一次类送到零，因为 $x=-y^2\in\mathfrak m^2$；$y,z$ 送到同名一次类。因此这个满射的核正是 $(x,y^2+z^2)$，给出所求初始理想。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4 题解。** 原理想齐次且单项式化，所以初始理想就是 $(x^2,xy,y^3)$：其中任一多项式的每个齐次部分仍在该理想内，局部单位不会改动它的最低次项（除非乘非零标量）。可保留的单项式只有 $1,x,y,y^2$，次数为 $0,1,1,2$，Hilbert 级数为 $1+2t+t^2$。其余关联分次层均为零；实际上 $\mathfrak m^3=0$，故有限长过滤的各层长度相加等于 $1+2+1=4$。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5 题解。** 换回 $x=u,y=v-u^2$，方程为
$$
(v-u^2)^2-u^3=v^2-2vu^2+u^4-u^3 .
$$
最低非零齐次部分为 $v^2$，所以切锥仍是双线，只是坐标换作 $u,v$。一般可逆局部变换把极大理想映到极大理想，并把每次幂映到相应幂，因而诱导关联分次环的同构。在标准坐标环的关联分次中，所有齐次函数由一次类以乘法生成；一次类的像恰是坐标变换的线性部分。因此这个诱导同态由线性部分决定，它把相应初始理想带到新的一侧，遂决定切锥上的变换。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 题解。** 最低次数为二，其项是 $xy$；三次项为 $x^3$。因此族方程为 $XY+t X^3=0$，零纤维为 $XY=0$。$t=c\ne0$ 时取 $x=cX,y=cY$，则 $xy+x^3=c^2(XY+cX^3)$；因为 $c^2$ 是单位，两个方程定义同构的曲线。零纤维是两坐标轴，非零纤维仍按原曲线的形状，只是坐标尺度不同。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 题解。** 取 $U=u t^{-1}$，则 $U^2=0$，且 $u=tU$。所以源 $k[t,U]/(U^2)$ 满射到 Rees 代数。源用 $1,U$ 作 $k[t]$ 基，没有 $t$ 挠；倒置 $t$ 后 $u=tU$ 给同构，故先前满射也单射。非零纤维与 $A$ 同构，零纤维是 $k[U]/(U^2)$，其中 $U$ 是在次数一的非零幂零元。原坐标 $u=tU$ 这个表达在零纤维确实变为零，但 $U$ 自己并没有消失。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 题解。** 若 $I=0$，只有 $j\le0$ 的 $A t^{-j}$ 层留下，环为 $A[t]$。零纤维为 $A$，与 $\operatorname{gr}_0 A=A$（集中于零次）一致。若 $I=A$，所有层均为 $A$，环为 $A[t,t^{-1}]$。这里 $t$ 是单位，商 $(t)$ 得零环，即零纤维为空概形；$\operatorname{gr}_A A$ 每层 $A/A$ 都为零，结论一致。两种情形的非零纤维都仍是 $A$。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 题解。** 在 (19.1) 中，$U=x^2t^{-1}$ 与 $t,x$ 生成整环，因为 $I$ 是主理想。它们满足 $tU=x^2$，所以候选商给一个满射。倒置 $t$ 后，$U$ 可被 $x^2t^{-1}$ 唯一消去，故变成同构。候选环没有 $t$ 挠：在多项式环中，若 $tH=(tU-x^2)G$，则素元 $t$ 不整除 $tU-x^2$，所以 $t\mid G$，从而 $H$ 已是该关系的倍数。这给倒置前的同构。零纤维即 $\operatorname{gr}_I A\cong k[x,U]/(x^2)$，其中 $x$ 来自 $A/I$，次数零；$U$ 对应 $x^2$ 在 $I/I^2$ 的非零类，次数一。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 题解。** 在商 $k[t,X]/(t^dF_t)$ 中，令 $h$ 为 $t^{d-1}F_t$ 的类。它非零：若在多项式环中 $t^{d-1}F_t=t^dF_t G$，由于 $t^{d-1}F_t$ 非零且多项式环是整环，可约去它得到 $1=tG$，矛盾。但 $th=0$，所以该 $k[t]$ 模有挠；若平坦，把 $k[t]\xrightarrow{\cdot t}k[t]$ 张量到这里仍应单射，矛盾。未约分模型的零纤维是全体 $k[X]$，而 (19.3) 的零纤维是 $k[X]/(f_d)$，确实保留了最低次关系。两个模型在 $t\ne0$ 时方程只差一个单位，但零纤维与平坦性并不因此相同。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 把两个因子的同名坐标分别记成 $u,v$，张量积是 $C=k[u,v]/(u^2,v^2)$。乘法映射将 $u,v$ 都送至 $k[u]/(u^2)$ 的 $u$，故核包含 $(u-v)$。反过来在 $C/(u-v)$ 中令 $v=u$，两条平方零关系都归为 $u^2=0$，所得恰是 $k[u]/(u^2)$。所以核就是 $(u-v)$。$u,v$ 都是幂零元，$C$ 只有一个素理想 $(u,v)$，其对角闭子概形也只有同一个点；同一拓扑像看不出是否额外加了 $u=v$。这个等式真的改变结构：两个环作为 $k$-向量空间的维数分别是四和二。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** 在混合两图上，$k[x,y]\to k[x,x^{-1}]$ 送 $x\mapsto x$、$y\mapsto\lambda x^{-1}$。因 $\lambda$ 可逆，像含 $x^{-1}$，故为满射。其核是 $(xy-\lambda)$：在商环中 $x$ 以 $y/\lambda$ 为逆，于是商环满足 $k[x,x^{-1}]$ 的泛性质，反向映射也正由该逆元写出。同图对使用乘法满射，两图换位给同一结论。由命题 20.3，概形分离。把第二张图的坐标改成 $\tilde y=y/\lambda$，过渡就成为 $\tilde y=x^{-1}$，与射影直线两张图的粘合完全一致。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 设 $A=k[x,y]$，$W=D(x)\cup D(y)$。两块局部化都嵌入重叠的环 $A_{xy}$，因而层的粘合性质给出 $\Gamma(W,\mathcal O)=A_x\cap A_y$。在 $A_{xy}=k[x^{\pm1},y^{\pm1}]$ 中，$A_x$ 只允许 $x$ 有负指数，$A_y$ 只允许 $y$ 有负指数。Laurent 展开唯一，所以交集就是 $A$。开浸入 $W\to\operatorname{Spec}A$ 的全局截面映射正是恒等 $A\to A$。若 $W$ 仿射，仿射反向对应会迫使开浸入是同构，但它漏掉 $(x,y)$，矛盾。两张平面仿射图在粘合后相交恰为 $W$，因此由命题 20.3，所得概形不分离。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 写 $R=k[\epsilon]/(\epsilon^2)$。对角线在 $\mathbb A^1_k\times_k\mathbb A^1_k$ 的方程为 $u-v=0$。两个态射合成到该乘积时给出 $u\mapsto0$、$v\mapsto\epsilon$，拉回方程是 $-\epsilon=0$。故等化子为 $\operatorname{Spec}(R/(\epsilon))=\operatorname{Spec}k$。它的集合像确实是整个 $T$ 的单点，但 $R$ 非约化，$(\epsilon)$ 是非零幂零理想。推论 20.6 用约化性排除的恰是这样的非零理想；这里两个态射也没有在一个稠密开子概形上一致，因为唯一稠密开是带完整结构的 $T$。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** 用两个分量 $h\circ\operatorname{pr}_X$ 与 $\operatorname{pr}_Y$ 得到 $X\times_S Y\to Y\times_S Y$。沿它拉回 $\Delta_{Y/S}:Y\to Y\times_S Y$。一个测试概形 $T$ 映入此拉回，等价于给出 $a:T\to X$ 与 $b:T\to Y$ 并满足 $h\circ a=b$；到对角线的额外分量已由 $b$ 唯一决定。因此这个拉回是 $X$，到 $X\times_S Y$ 的态射正是 $(\mathrm{id}_X,h)$。$Y/S$ 分离使 $\Delta_{Y/S}$ 为闭浸入，故其换底也是闭浸入。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 若 $\mathfrak p$ 同时不含 $a,b$，两者在剩余域均为单位，纤维环是 $\kappa(\mathfrak p)[T_0,T_1]/(T_0^2,T_1^2)$。次数三中的每个单项式都至少含一项的平方，所以第三层为零，纤维空。不过第二层仍有非零的 $T_0T_1$，因为它不是两条平方单项式关系的倍数，故不能用第二层判断为空。若 $a\in\mathfrak p$，则齐次点 $[1:0]$ 满足两条方程；若 $b\in\mathfrak p$，$[0:1]$ 满足。不需再限制另一个系数。故像是 $V(a)\cup V(b)=V(ab)$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 唯一标准图令 $T_0$ 可逆，$A[T_0,T_0^{-1}]$ 的零次部分是 $A$，故 $\mathbf P^0_A\cong\operatorname{Spec}A$。在该图上齐次方程除以 $T_0^2$ 得 $a=0$，直接给像 $V(a)$。另用次数判据：在 $a\notin\mathfrak p$ 时，$T_0^2$ 在纤维环里已为零，整层次数二都为零；若 $a\in\mathfrak p$，纤维环就是 $\kappa(\mathfrak p)[T_0]$，每个非负次数都有非零单项式，因而纤维不空。两法所得相同，即使 $A$ 有幂零元也成立。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** 到任一 $\mathfrak p\in\operatorname{Spec}k[\lambda]$，设 $\ell$ 为 $\lambda$ 在剩余域 $\kappa(\mathfrak p)$ 的像。在图 $T_1\ne0$ 中置 $y=T_0/T_1$，纤维环为 $\kappa(\mathfrak p)[y]/(y^2-\ell)$。这是由首一二次多项式取商所得的非零环，必有素理想，故纤维不空，不需要多项式在剩余域分裂。没有点同时满足 $T_1=0$ 及 $T_0^2=\ell T_1^2$：在另一图 $T_0\ne0$，这会使 $1=0$。所以整条纤维已在 $T_1$ 图中。特别地，$\lambda=0$ 时其概形是 $\operatorname{Spec}k[y]/(y^2)$，支撑为 $[0:1]$，但还带平方为零的非零元 $y$，不是约化点。计算没有除以二。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 给非全零齐次坐标，记各非零分量的 $t$-赋值的最小值为 $m$。同乘 $t^{-m}$ 后，所有新坐标 $b_i=t^{-m}a_i$ 都属于 $R$，且至少有一个 $b_j$ 为单位。令第 $j$ 张标准图的坐标 $T_i/T_j$ 取 $b_i/b_j\in R$，定义所需 $k$-态射，泛点回到原齐次坐标。在 $\operatorname{Spec}R$ 上泛点是稠密开，$R$ 约化，而射影空间分离。由推论 20.6，延伸唯一。对题中例子，同乘 $t$ 得 $[t:1:t^3]$，把系数在闭点取模 $t$ 得 $[0:1:0]$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 每个仿射底开集的逆像可由它在两张图里的两个仿射副本覆盖，坐标环都是底环本身，故有限型。任取换底 $S'\to\mathbb A^1_k$，所得空间仍由两个 $S'$ 的开副本覆盖，沿拉回的 $D(t)$ 粘合，且每个副本到 $S'$ 都是恒等。一个闭集在每个副本中的交是该副本的闭集，所以投影像是 $S'$ 中两个闭集的并，因而闭；换底任意，故普遍闭。但相对底的混合两图的纤维积是 $\mathbb A^1_k$，相对对角限制为 $D(t)\hookrightarrow\mathbb A^1_k$，像不闭。故失败的是分离，不满足适当性。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解 22.1。** 乘 $T_0T_1$ 只是把多项式的单项式指标平移，因此即使 $A$ 有零因子，原分次模映射也是单射。命题 22.1 保持正合，层化后的余核是 $\widetilde{P/(T_0T_1)}$。在 $U_0$ 上取 $s=T_1/T_0$、$t=T_2/T_0$，除去单位 $T_0^2$ 后方程是 $s=0$，环为 $A[s,t]/(s)$。在 $U_1$ 上取 $s'=T_0/T_1$、$t'=T_2/T_1$，环为 $A[s',t']/(s')$。在 $U_2$ 以 $x=T_0/T_2$、$y=T_1/T_2$ 作坐标，方程为 $xy=0$，环为 $A[x,y]/(xy)$。在任意素理想中，积为零要求至少一个因子为零，故闭像是 $T_0=0$ 与 $T_1=0$ 的并。事实上，多项式基还给出 $(T_0)\cap(T_1)=(T_0T_1)$，所以这是它们的概形并。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解 22.2。** 模 $M$ 集中在次数零，$M_0=A$。局部化于任一个 $T_i$ 时，本来将整个模消去的 $T_i$ 变成单位，所以 $M_{T_i}=0$，从而 $\widetilde M=0$。给出的全局截面映射即 $A\to0$，在 $A\ne0$ 时不是同构。命题 22.4 处理的是多项式环自身的分次平移 $P(d)$，并利用各局部化都在同一个 Laurent 多项式环里有忠实表示；它没有断言任意分次模的每层都能从对应的层恢复。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解 22.3。** 命题 22.4 将全局截面认成 $\mathbb Z[T_0,T_1,T_2]_2$。可按下列次序取基：
$$
T_0^2,\quad T_0T_1,\quad T_0T_2,\quad T_1^2,\quad T_1T_2,\quad T_2^2 .
$$
令 $s=T_0/T_1$、$t=T_2/T_1$。用 $T_1^2$ 作单位，依次除以这个单位，得到 $s^2,s,st,1,t,t^2$。不存在负总次数的普通多项式，所以 $\mathcal O(-1)$ 的全局截面为零。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解 22.4。** 两图的坐标满足 $u=t^{-1}$，所以在交集上 $du=-t^{-2}dt$。扭层 $\mathcal O(-2)$ 的两个单位 $T_0^{-2},T_1^{-2}$ 满足 $T_1^{-2}=t^{-2}T_0^{-2}$。因此把第一图上的单位送到 $dt$，把第二图上的单位送到 $-du$，则 $-du=t^{-2}dt$，正与扭层的换图相容。二者都是各图上的自由基，故得到全局同构。在特征二时负号等于正号，但这份同一公式仍成立。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解 22.5。** 在每张图上，取一个映到 $1\in\mathcal O_X$ 的向量 $v$，如 (22.3) 的 $v_i^{(i)}$。于是把核的顶次楔积 $\xi$ 送至 $\xi\wedge v$，给出它与中间项行列式线的同构。改一个提升会把 $v$ 改成 $v+w$，其中 $w$ 在秩 $r$ 的核内；$\xi\wedge w$ 是核中的 $r+1$ 次楔积，等于零。故这个构造与局部提升无关，可在重叠上粘合，不必有全局分裂。中间项是 $r+1$ 个同一线丛 $\mathcal O_X(-1)$ 的直和，行列式是它们的张量积 $\mathcal O_X(-r-1)$，所求即得。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解 23.1。** $H^0$ 消失，因为次数 $-4$ 没有普通多项式；$H^1$ 和高于二次的群按 (23.2) 都消失。第 $2$ 次要三个指数全负、和为 $-4$，因此恰有一个等于 $-2$，其余为 $-1$。所以 $H^2$ 是自由秩三的 $\mathbb Z$-模，三条基为
$$
[T_0^{-2}T_1^{-1}T_2^{-1}],\qquad
[T_0^{-1}T_1^{-2}T_2^{-1}],\qquad
[T_0^{-1}T_1^{-1}T_2^{-2}].
$$

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解 23.2。** 负指数集为 $\{0\}$，所以零次、一次、二次的允许指标集依次是 $\{0\}$、$\{0,1\},\{0,2\}$ 和 $\{0,1,2\}$。按这个顺序记录坐标，(23.1) 给出
$$
0\longrightarrow A\xrightarrow{\ a\mapsto(-a,-a)\ }A^2
\xrightarrow{\ (b,c)\mapsto b-c\ }A\longrightarrow0 .
$$
因为删除零后的指标集不可用，其对应的余链坐标都取零。第一个箭头单射，第二个的核是 $\{(b,b):b\in A\}$，恰等于第一个的像；第二个箭头满射，因为 $z$ 是 $(z,0)$ 的像。所有次均正合，不要求除以任何元素。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解 23.3。** 唯一标准图的环是 $\bigl(A[T_0,T_0^{-1}]\bigr)_0=A$。第 $d$ 层总由 $T_0^d$ 生成，哪怕 $d<0$，所以 $\mathcal O(d)$ 在这个图上是自由秩一层，$H^0=A\,T_0^d$。图是仿射，故所有正次上同调都为零。在单项式分解中，$d\ge0$ 的单项式的负集为空，而 $d<0$ 的单项式的负集是全指标集；两类都会落在同一个上同调次数零，因为这里 $r=0$。任给 $d$ 恰出现其一，不能将 (23.2) 中只有在 $r\ge1$ 才互异的两个次数行当作分开的约束。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解 23.4。** 第二个因子为 $H^2(\mathbf P_A^2,\mathcal O(-4))$。依次取
$$
[T_0^{-2}T_1^{-1}T_2^{-1}],\qquad
[T_0^{-1}T_1^{-2}T_2^{-1}],\qquad
[T_0^{-1}T_1^{-1}T_2^{-2}].
$$
由 $T_i$ 乘第 $i$ 个基，指数恰全变为 $-1$，所以读出的系数是一。由不同的 $T_j$ 相乘时，它的指数由 $-1$ 变为零，因此乘积的 Laurent 单项式有一个非负指数，在第 $2$ 次没有贡献。故矩阵就是 $3$ 阶单位矩阵。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解 23.5。** 在每个交集上，把系数从 $A$ 换成 $A'$ 后，允许的单项式与次数都不变。故自然的换底比较映射在 Čech 余链上就是逐单项式对系数扩标量。引理 23.1 中每个被收缩掉的分量用的收缩只含 $1,-1$，扩标量后仍收缩；空负集保留的对角系数和全负集保留的顶次系数也分别仍是一份底环。换言之，(23.2) 的每个基正式被送到 $A'$ 上同一个单项式的类，上同调的换底映射因而为同构，无需保一般正合列，也不需 $A'$ 平坦。当 $r=2,d=-5$ 时，令 $\beta_i=-\alpha_i-1$，三个非负 $\beta_i$ 的和为二，有 $\binom{4}{2}=6$ 种，换底后维数为六。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**练习 24.1 解答。** 乘 $T_0^m$ 后，以 $T_0^{m-2}$ 为 $\mathcal O_X(m-2)$ 的框架时，系数仍是原局部多项式。一个次数 $m-2$ 的齐次多项式除以 $T_0^{m-2}$，在 $T_1/T_0,T_2/T_0$ 两变量中的总次数不超过 $m-2$；若 $m<2$ 则全局截面本来就是零。原系数含非零的三次项，故必须 $m-2\ge3$。取 $m=5$ 时，齐次多项式
$$
T_0^3+T_0 T_1^2+T_2^3
$$
正好有要求的局部系数，所以五为最小。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**练习 24.2 解答。** 在 $U_0$ 内，$T_0^2$ 对应单位方程，故二重直线与 $U_0$ 的交为空，所有截面在这里为零。另一方面在 $U_1$ 用 $T_1$ 作框架，$T_0\cdot1$ 对应 $u=T_0/T_1$ 在 $k[u,v]/(u^2)$ 中的类，其中 $v=T_2/T_1$。该类不为零。乘上 $T_0^2$ 后在每张图上的系数都是定义方程的零类，故最小乘方是二。引理中两张图的截面之差在再交 $U_i$ 后为零，却可能在原交集上非零；这里正展示局部化杀掉非零截面的机制，需用坐标的额外幂将差实际杀掉。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**练习 24.3 解答。** 扭转后是 $\mathcal O_X(d-a)\oplus\mathcal O_X(d+b)$。$m\ge0$ 时 $\mathcal O_X(m)$ 由 $T_0^m,T_1^m,T_2^m$ 生成，因为各标准图上相应项是框架；$m<0$ 时没有全局截面，故不能生成。若直和全局生成，投影到任一分量也须生成该分量。于是全局生成恰在 $d\ge a$。

第二十三章表明 $\mathbf P_k^2$ 的所有 $\mathcal O_X(m)$ 的一阶上同调都为零，二阶非零恰在 $m\le-3$，更高阶一直为零。故全消没要求 $d-a\ge-2$ 且 $d+b\ge-2$，等价于 $d\ge a-2$。前一条件一旦失效，第一分量已产生非零二阶群，不能被直和的别项抵消，所以阈值精确。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**练习 24.4 解答。** 扭转定义序列得
$$
0\to\mathcal I_Z(d)\to\mathcal O_X(d)\to\mathcal O_Z(d)\to0.
$$
依 $T_0^d$ 的框架，点上的截面空间是 $k$。当 $d\ge0$ 时，$T_0^d$ 限制为该空间的基，故全局截面到点的映射满射；当 $d<0$ 时 $\mathcal O_X(d)$ 没有全局截面。又 $H^1(X,\mathcal O_X(d))=0$，所以 $H^1(X,\mathcal I_Z(d))$ 在 $d\ge0$ 时为零，在 $d<0$ 时同构于 $k$。

齐次理想由 $T_1,T_2$ 生成，因此 $\mathcal I_Z(1)$ 由它们的两个全局截面生成；更高扭数可乘全局生成的线丛继续生成。$d<0$ 时因嵌入 $\mathcal O_X(d)$ 而无全局截面；$d=0$ 时常数到点的限制为同构，因此同样没有非零截面。理想层在点外非零，故这些扭数都不可能全局生成。最小的是一。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**练习 24.5 解答。** 核是 $\mathcal O_X(-2)$，由列 $(-T_1,T_0)^\mathsf{T}$ 嵌入：在 $U_0$ 除以相应的框架，核由 $(-T_1/T_0,1)^\mathsf{T}$ 生成；在 $U_1$ 相应列为 $(-1,T_0/T_1)^\mathsf{T}$，同样生成，且两图的公式来自同一齐次映射。

$d=0$ 时全局截面箭头是 $0\to k$，不满射。连接映射 $k\to H^1(X,\mathcal O_X(-2))$ 是同构，因为其左边没有截面像，右边的 $H^1(X,\mathcal O_X(-1)^{\oplus2})$ 为零。$d=1$ 时核扭为 $\mathcal O_X(-1)$，其一阶上同调为零；这时 $k^2\to S_1$ 是把两个基向量送到 $T_0,T_1$ 的同构。局部满射未曾改变，变化的是连接映射的目标群。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**练习 25.1 解答。** 模掉单项式理想后，幸存单项式恰是不含 $T_0$ 的 $T_1^iT_2^j$，以及含一份 $T_0$ 而不含 $T_1$ 的 $T_0T_2^j$，其中各指数非负。前一族给 $1/(1-z)^2$，后一族给 $z/(1-z)$，故
$$
H_M(z)=\frac1{(1-z)^2}+\frac z{1-z},
\qquad
P_M(t)=t+2.
$$
在每个 $d\ge1$ 时第二族恰多出 $T_0T_2^{d-1}$ 一项，普通直线只有第一族，故其多项式是 $t+1$。在 $d=0$ 时第二族尚无贡献，实际维数为一。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**练习 25.2 解答。** 度数 $e=4$ 给 $P_{\mathcal O_C}(t)=4t-2$，故 $p_a(C)=3$。扭转平面曲线序列得
$$
0\to\mathcal O_X(d-4)\to\mathcal O_X(d)\to\mathcal O_C(d)\to0.
$$
对 $d=-1,0,1$，$H^0(X,\mathcal O_X(d-4))=0$ 且 $H^1(X,\mathcal O_X(d-4))=0$，故 $H^0(C,\mathcal O_C(d))$ 的维数依次为 $0,1,3$。另一方面 $H^1(X,\mathcal O_X(d))$、$H^2(X,\mathcal O_X(d))$ 都为零，所以 $H^1(C,\mathcal O_C(d))$ 与 $H^2(X,\mathcal O_X(d-4))$ 同构，维数依次为 $6,3,1$。同一正合列还给 $H^2(C,\mathcal O_C(d))=0$（右方是零的三阶上同调）。因此三个 Euler 示性数分别为 $-6,-2,2$，正等于 $4d-2$ 在这三次的值。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**练习 25.3 解答。** $T_0^2$ 非零且在多项式整环内不是零因子。模去它后所得环以 $1,T_0$ 为 $k[T_1,T_2,T_3]$ 上的自由基，乘 $T_1^3$ 在每个分量都是单射，且两式生成真理想，故为正则序列。分次商的基为 $T_0^iT_1^j T_2^uT_3^v$，$0\le i\le1$、$0\le j\le2$、$u,v\ge0$。在次数 $d$ 有
$$
\dim_k (S/(T_0^2,T_1^3))_d
 =\sum_{i=0}^1\sum_{j=0}^2\max\{d-i-j+1,0\}.
$$
对 $d\ge2$，内项本已非负，和为 $6(d+1)-3-6=6d-3$。而 $d=1$ 的维数为四，不等于多项式的三，所以最小稳定次数是二。由 $(a,b)=(2,3)$ 的空间完全交公式，常数项为 $-3$，得 $p_a(C)=4$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**练习 25.4 解答。** 令 $u_d=\chi(\mathcal F(d))$。由 (25.1) 有 $u_{d-3}=u_d-3u_{d-1}+3u_{d-2}$。依次用 $d=2,1,0$ 得
$$
u_{-1}=16-27+12=1,\qquad
u_{-2}=9-12+3=0,\qquad
u_{-3}=4-3+0=1.
$$
现在次数不超过二的多项式被 $0,1,2$ 三点确定。$(t+2)^2$ 在这三点分别为 $4,9,16$，故即所求；负次数三个新值也与它相合。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**练习 25.5 解答。** 在 $T_0=0$ 处，齐次方程的值只剩首项 $T_1^e$，在那里 $T_1$ 不可能也为零，故与无穷远点的交为空。整个 $Z$ 在 $U_0$ 上等于 $\operatorname{Spec}(k[x]/(p))$，其坐标域对 $k$ 的维数是 $e$。$T_0^d$ 给每个扭层一个框架，故 $H^0(Z,\mathcal O_Z(d))$ 的维数恒为 $e$；$Z$ 仿射，高阶群为零，所以 $\chi(\mathcal O_Z(d))=e$ 对全部整数 $d$ 成立。

记齐次方程为 $F$。它非零，故 $S(-e)\xrightarrow{F}S$ 单射，而 $\dim_k S_d=d+1$ 对 $d\ge0$。因此齐次商第 $d$ 次的维数为
$$
d+1-\max\{d-e+1,0\}=\min\{d+1,e\}.
$$
当 $e\ge2$ 且 $0\le d\le e-2$ 时它严格小于 $e$；其余非负次数已和几何上的截面维数一致。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解答。** 对五次式有 $w=5-2-1=2$。在 $d=0,1,2,3$ 时，还没有次数五的关系参与截面计数，所以 $h^0$ 依次为 $1,3,6,10$。对偶给 $h^1=\dim_k R_{2-d}$，四次取值依次为 $6,3,1,0$。因此 $\chi$ 分别是 $-5,0,5,10$，与 $5d-5$ 完全一致。$d>2$ 时对偶的齐次片恒为零，而 $d=2$ 时仍为一维，故永久消失的最小非负扭数是三。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解答。** $n=3$、$a=2$，故 $w=-2$。顶次对偶给
$$
h^2(X,\mathcal O_X(-2))=\dim R_0=1,\qquad
h^2(X,\mathcal O_X(-3))=\dim R_1=4.
$$
一次上同调夹在环境空间的 $H^1(\mathcal O_P(d))$ 与 $H^2(\mathcal O_P(d-2))$ 之间，两者对每个 $d$ 都为零，故一次群全消失。在 $U_1$ 上 $u=T_0/T_1$ 是 $k[u,v,w']/ (u^2)$ 中非零且平方为零的类，其中 $v=T_2/T_1,\ w'=T_3/T_1$。因此这个对子不是由光滑性得到的：顶次配对成立，同时这个概形仍有幂零结构。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解答。** 乘 $f$ 时，第一个 Laurent 类的 $T_0^2$ 部分和第二个类的 $T_1T_2$ 部分都给 $[T_0^{-1}T_1^{-1}T_2^{-1}]$；其余两项因有某个非负指数而在顶次上同调中消失。因此两类之差被 $f$ 杀掉，确实由唯一的 $\alpha\in H^1(X,\mathcal O_X(-3))$ 给出。这里 $w=-1$，要配对的次数是 $w-d=2$。乘 $T_0^2$ 后只有第一个类给全负且指数全为 $-1$ 的项，系数为一，故迹配对等于一。换成 $-T_1T_2$ 也同样得一，符合它与 $T_0^2$ 在 $R_2$ 中同类。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解答。** 在有限图，$2y\,dy=(3x^2-1)\,dx$，故 $\omega$ 在 $y=0$ 邻域可改写成 $dy/(3x^2-1)$。这几点的 $x$ 为 $0,\pm1$，分母分别为 $-1,2,2$，特征不为二时都非零。无穷远点是 $[0:1:0]$，在 $Y=1$ 图是 $u=v=0$。关系及其微分为
$$
v=u^3-uv^2,\qquad (1+2uv)\,dv=(3u^2-v^2)\,du.
$$
在两图重叠，$x=u/v,\ y=1/v$，故
$$
\omega=\frac{v\,du-u\,dv}{2v}
      =-\frac{du}{1+2uv}.
$$
后一个等式来自 $v(1+2uv)-u(3u^2-v^2)=-2v$，用到了原方程。右式在原点的分母为一，并且 $du$ 是该处微分的局部基（$dv$ 由前一式消去），故微分正则且不为零。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解答。** 用 (26.1) 计算连接映射时，在标准仿射覆盖上先将给定的余循环提升到环境扭层的 Čech 上链，再取它的微分。微分在商中为零，所以等于 $f$ 乘某个上链 $\beta$；连接类正是 $[\beta]$。换成 $bf$ 但保留同一个提升，需改用 $b^{-1}\beta$，故所有这些连接映射乘 $b^{-1}$。环境迹没有改变，于是本章由方程得到的 $\operatorname{Tr}_X$ 及相应乘积配对都乘 $b^{-1}$；完美性不受影响。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 解答。** 空间有六个一次坐标，三条关系都是二次，故 $h^0(\mathcal O_X(1))=6$。次数二空间原有 $\binom72=21$ 维，三条二次式线性无关：若后来某条是前面几条的线性组合，它在相应商环里为零，不能是非零因子。故 $h^0(\mathcal O_X(2))=18$。此时 $w_3=2+2+2-5-1=0$、$n_3=2$，由 (27.2)，$d=0,-1,-2$ 时的 $h^2$ 依次是 $1,6,18$。若 Jacobian 满行秩，则伴随公式给 $\omega_X\cong\mathcal O_X$。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 解答。** $w_2=2+3-3-1=1$。四个指定扭数的零阶维数依次为 $0,1,4,9$；在次数二，十个二次单项式恰扣掉一个二次关系，三次关系尚不参与。由对偶，一阶维数是 $\dim (R_2)_{1-d}$，依次为 $9,4,1,0$。所以四个 Euler 示性数为 $-9,-3,3,9$，分别是 $6d-3$ 在 $-1,0,1,2$ 的值。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 解答。** 在模 $T_0^2$ 后，$T_0$ 的类非零，却被乘 $T_0T_1$ 杀掉，所以第二次乘法已经不是单射。模去两条关系后，基由两族单项式组成：不含 $T_0$ 的 $T_1^iT_2^jT_3^\ell$，以及恰有一个 $T_0$、不含 $T_1$ 的 $T_0T_2^jT_3^\ell$。当 $d\ge1$ 时第一族有 $\binom{d+2}{2}$ 个，第二族有 $d$ 个，故维数为 $\binom{d+2}{2}+d$。这是二次多项式，并非真正 $(2,2)$ 完全交的线性多项式 $4d$。按两条次数机械作差，会漏掉第二次乘法的非零核。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 解答。** 在 $X$ 上 $U_0,U_1$ 都为空，故给出的一阶上链自动是余循环。先提升到 $X_1=V(T_0^2)$，仍只在 $(2,3)$ 上用 $T_0T_1/(T_2T_3)$。$U_0$ 在 $X_1$ 上为空，因此只需看三重交 $(1,2,3)$；微分在那里是从首位删去 $1$ 的项，符号为正，值为 $T_0T_1/(T_2T_3)$。除以 $T_1^2$，得 $H^2(X_1,\mathcal O_{X_1}(-2))$ 的余循环在 $(1,2,3)$ 上是 $T_0/(T_1T_2T_3)$。

将该二阶上链再提升到环境 $\mathbf P_k^3$，仍只在 $(1,2,3)$ 上取同样的 Laurent 式。其微分在四重交上为正的该式；用第一条定义方程 $T_0^2$ 去除后，正是
$$
\frac{1}{T_0T_1T_2T_3}.
$$
这是一条顶次迹为一的类。两次连接映射的复合即 $\operatorname{Tr}_2$，所以原来的一阶类的迹为一；它也因此不可能是边界。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**练习 27.5 解答。** 直接展开
$$
df\wedge dg\wedge dz=(f_xg_y-f_yg_x)\,dx\wedge dy\wedge dz.
$$
因此在 $J$ 可逆处，$dz/J$ 作为商微分的代表与余法基 $df,dg$ 一起给出环境体积形式。若改用 $J_{xz}=f_xg_z-f_zg_x$，则 $df\wedge dg\wedge dy=-J_{xz}\,dx\wedge dy\wedge dz$，因为 $dx,dz,dy$ 要互换最后两位。所以在该图用 $-dy/J_{xz}$。在两个子式都可逆的交集上，这两条式的差与 $df\wedge dg$ 的外积为零，因而该差在 $df,dg$ 的张成空间中；它们在 $\Omega^1_X$ 的商中代表同一个典范微分。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**练习 28.1 解答。** 乘 $t$ 把 $1$ 送到 $t$、把 $t$ 送到 $ut-v$，矩阵为 $\begin{pmatrix}0&-v\\1&u\end{pmatrix}$，迹为 $u$。由 $t^2=ut-v$，乘 $t^2$ 的迹为 $u^2-2v$，而 $\operatorname{Tr}(1)=2$。所以迹配对矩阵和行列式为
$$
\begin{pmatrix}2&u\\u&u^2-2v\end{pmatrix},\qquad
2(u^2-2v)-u^2=u^2-4v .
$$
在特征二的域上行列式为 $u^2$，是单位当且仅当 $u\ne0$，由定理 28.2 这正是有限 étale 的条件。也可检查定义方程的导数在特征二下是常量 $-u$。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**练习 28.2 解答。** 有理函数的平方在不可约因子 $s$ 处的阶是偶数，而 $s$ 的阶是一。因此 $t^2-s$ 在 $k$ 上无根，作为二次式不可约，$B$ 是域。第十四章的商代数微分公式给 $\Omega_{B/k}=B\,dt/(2t\,dt)=B\,dt$，并不为零。若在 $\bar k$ 中取 $a^2=s$，则换底后为 $\bar k[t]/((t-a)^2)$，其中 $t-a$ 非零但平方为零。由此既可用微分非零排除 étale，也可用几何纤维中的幂零方向排除；不能用原代数是域反驳这两项证据。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**练习 28.3 解答。** 取 $e_i$ 为第 $i$ 项等于 $1$ 的坐标元。$e_i e_j=0$ 若 $i\ne j$，而 $\operatorname{Tr}(e_i^2)=1$，所以迹对偶基还是 $e_1,e_2,e_3$。于是 $\delta=\sum_{i=1}^3 e_i\otimes e_i$。张量积的九个坐标由 $e_i\otimes e_j$ 给出，乘法 $\mu$ 把它送到 $e_i e_j$，故保留 $i=j$ 的三个坐标，消去其余六个。$1-\delta$ 恰是这六个非对角坐标的单位元之和，因此 $\ker\mu=(1-\delta)(B\otimes_A B)$。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**练习 28.4 解答。** $(\epsilon,0)$ 是 $B$ 的非零平方零元，所以 $B$ 本身不约化。可是 $B$ 作为 $A$-模以两个坐标幂等元为基，迹配对为 $((b_1,b_2),(c_1,c_2))\mapsto b_1c_1+b_2c_2$，矩阵是单位阵。定理 28.2 说明它有限 étale。每个到域的底环映射都把 $\epsilon$ 送到零，故几何纤维是两份相应几何底域的直积，没有继承原底环的幂零元。这里的性质是**相对**于 $A$，不要求 $A$ 或 $B$ 绝对约化。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**练习 28.5 解答。** 对 $i+j>0$，$t^{i+j}$ 为幂零元（若 $i+j\ge r$ 已为零），故它的乘法迹为零。只有位置 $(1,1)$ 对应乘 $1$，迹是维数 $r$ 在 $k$ 中的像，所以矩阵为 $\operatorname{diag}(r,0,\ldots,0)$。若这个标量非零，根基恰是 $(t)$；若特征整除 $r$，矩阵全零，根基为整个 $D$，包含并非幂零的 $1$。因此在一般非约化代数里，迹配对的根基可以严格大于幂零根基。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**练习 29.1 解答。** 写 $a=1+a_1t+a_2t^2+a_3t^3\bmod t^4$。平方系数依次给 $2a_1=1$、$2a_2+a_1^2=0$、$2a_3+2a_1a_2=0$，故
$$
a=1+\tfrac12 t-\tfrac18 t^2+\tfrac1{16}t^3\bmod t^4 .
$$
常数项为 $1$ 使 $a$ 是单位。写 $z$ 为 $Z$ 在 $C$ 中的类，则 $(z/a)^2=1$；两幂等元为 $e_\pm=(1\pm z/a)/2$。直接平方用到 $(z/a)^2=1$，两者相乘为零、相加为一；模 $t$ 后，$e_+$ 和 $e_-$ 分别在根 $+1$、$-1$ 上取 $1$，在另一根上取 $0$，正好给所需分支。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**练习 29.2 解答。** 按例题 29.4，秩是 $a+2b$，所以仅有 $(a,b)=(4,0),(2,1),(0,2)$。过闭纤维可把自同构读成实代数自同构：它必须置换原始幂等元，只能在同构的域因子之间置换。实因子自身没有非平凡的实代数自同构；每个复因子可以独立选恒等或共轭。因此数目是 $a!\,b!\,2^b$，三者分别为 $24,4,8$。置换两个复因子改变它们的幂等元，而因子内共轭固定该幂等元，只改变它所支撑的复系数，二者是不同操作。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**练习 29.3 解答。** 首一关系使 $B$ 是秩三自由模；闭纤维的 $Z(Z-1)(Z+1)$ 有三个互异线性因子，故是 $\mathbb R^3$。上章判据给有限 étale，定理 29.3 或提升三个正交幂等元给 $B\simeq A^3$。在根 $0$ 的分支，写 $z=a_1t+a_2t^2+a_3t^3\bmod t^4$。代入后一次、二次、三次系数分别是 $1-a_1,-a_2,a_1^3-a_3$，故 $z=t+t^3\bmod t^4$。事实上三个根都可用导数不为零逐阶提升，三根之差各有非零常数项，从而可以用中国剩余定理核对分裂；单个根只提供其中一个因子。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**练习 29.4 解答。** 由等价可在 $\mathbb R^2$ 与 $\mathbb R^2\times\mathbb C$ 之间计数。向一个域因子作保单位的映射时，从直积来的原始幂等元必恰有一个取 $1$，其余取零；随后只需给那个源因子到当前目标域的映射。对 $B\to C$，三个目标因子各可选择 $B$ 的两个实因子之一，且实标量在实或复目标中的映射都已固定，故 $2^3=8$。对 $C\to B$，两个实目标都只能选择两个实源因子之一，因为没有 $\mathbb R$-代数映射 $\mathbb C\to\mathbb R$；否则 $i$ 的像会是实数中的 $-1$ 的平方根。所以得 $2^2=4$ 个。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**练习 29.5 解答。** $B_0$ 由首一式给出秩二自由模，迹行列式为 $4(1+t)$，在 $A_0$ 中是单位，因为常数项不为零；故有限 étale。$A_0\times A_0$ 的迹配对是单位阵，也有限 étale。模 $t$ 后，$Z^2-1$ 的两个因子互素，所以二者的闭纤维都是 $\mathbb Q^2$。但是 $\mathbb Q(t)$ 中任一非零有理函数的平方在 $t+1$ 处的阶为偶数，而 $1+t$ 的阶为一。故 $Z^2-(1+t)$ 在分式域不可约，$B_0\otimes_{A_0}\mathbb Q(t)$ 是域；由于 $B_0$ 在 $A_0$ 上无挠，原来就嵌入这个域，于是没有非平凡的幂等元。$A_0\times A_0$ 有坐标幂等元，二者不同构。这说明仅在闭纤维分裂，还不能无条件地回到底环分裂。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**练习 30.1 解答。** 负指数在 $x,z$，因此允许的局部化集合只有 $\{1,3\}$ 与 $\{1,2,3\}$。同一个单项式 $x^{-2}z^{-1}$ 在这两个分量出现，分别为第二和第三次。插入索引 $2$ 时已有且仅有一个更小索引 $1$，故微分为 $k\xrightarrow{-1}k$，没有上同调；特征二时负号变正，但仍是同构。若改成 $(-2,-1,-1)$，三个索引都必须倒置，仅保留第三次的一份 $k$，其非零基元为 $x^{-2}y^{-1}z^{-1}$ 的类。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**练习 30.2 解答。** 双变量 Koszul 上链的末项是一份 $S$，倒数第二项到它的像为 $(x^q,y^q)$，故 $\operatorname{Ext}^2$ 的底层模是 $S/I_q$。转移映射由乘 $xy$ 给出，而在 (30.2) 中由 $\bar f\mapsto [f/(x^q y^q)]$ 将各层送到顶次。若改用 $q+1$，分子乘 $xy$，故是同一分式。若分子被 $x^q$、$y^q$ 整除，其对应项来自 $S_y$、$S_x$，在顶次商中正好消失。$q=3$ 时 $x^2y$ 对应 $x^{-1}y^{-2}$，两坐标指数都负，故非零；$x^3$ 已在 $I_q$ 中，分式 $y^{-3}$ 也来自 $S_y$，故像为零。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**练习 30.3 解答。** 因为 $x^2=0$，倒置 $x$ 的模为零，所以 $M_x=M_{xy}=0$，增广复形只剩
$$
k[x]/(x^2)[y]\longrightarrow k[x]/(x^2)[y,y^{-1}]
$$
位于第零和第一次数。这是系数环上给 Laurent 多项式的自然包含，故核为零。余核由 $\{y^{-a},xy^{-a}:a\ge1\}$ 作基，是 $H^1_{\mathfrak m}(M)$。所有其他次数均为零。这里不能以为 $M$ 中有幂零的 $x$ 就意味着每个元素都在 $H^0_{\mathfrak m}$：还必须被足够大次数的 $y$ 一起杀掉。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**练习 30.4 解答。** 所有含至少一个坐标倒置的 $k$ 局部化都是零，故 $H^0_{\mathfrak m}(k)=k$、其余为零。对 $S$ 只在第二次有 $E$，所以长正合列给
$$
H^0_{\mathfrak m}(M)=0,\qquad H^1_{\mathfrak m}(M)\cong k,\qquad
H^2_{\mathfrak m}(M)\cong E,
$$
再高次数为零。在 $D(x)$ 或 $D(y)$ 上，$M$ 已包含单位理想（$x$ 或 $y$ 可逆），因而 $\widetilde M|_U=\mathcal O_U$，全局截面是 $S$。限制像只有理想 $(x,y)$，未延伸的常数项构成 $S/M=k$，正好给出第一局部上同调。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**练习 30.5 解答。** 局部上同调只在第三次有 $E$，故 (30.4) 给 $H^1(U,\mathcal O_U)=0$ 与 $H^2(U,\mathcal O_U)=E$。用 (30.5)，射影问题取 $E$ 的内次数 $-4$。三个指数都负且和为 $-4$ 时，恰一个是 $-2$、另外两个是 $-1$，所以维数三，一组基为 $x^{-2}y^{-1}z^{-1},x^{-1}y^{-2}z^{-1},x^{-1}y^{-1}z^{-2}$。注意上同调次数 $2$ 来源于增广错一格，$-4$ 则只用于筛掉无关的 Laurent 项。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**练习 31.1 解答。** 写指数为 $-(a_i+1)$，$a_i\ge0$；总次数 $-d-r$ 等价于 $\sum a_i=r$。非负有序拆分数为 $\binom{r+d-1}{d-1}$，就是维数。对 $x_1x_2$ 指数组为 $(1,1,0)$，其唯一产生留数的 Laurent 基元是 $x_1^{-2}x_2^{-2}x_3^{-1}$。它在 $E$ 中位于 $-5$ 次，而 $x_1x_2$ 在 $S(-3)$ 中位于 $2+3=5$ 次；相乘为 $x_1^{-1}x_2^{-1}x_3^{-1}$，恰为留数定义所需。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**练习 31.2 解答。** 由方程次数三、$d=2$，超曲面计算给 $\underline{\operatorname{Ext}}^1(M,S(-2))=M(1)$。其零次为 $M_1$，由 $x,y$ 张成，故按分次局部对偶所求维数为二。直接看 Čech，倒置 $x$ 的项为零，故 $H^1=M_y/M$，基是 $x^j y^{-a}$（$0\le j\le2,a\ge1$）。要取零次就是 $j=a$，只剩 $xy^{-1},x^2y^{-2}$，同样是二维。特别是不能在 Ext 计算后把 $M(1)_0$ 当作 $M_0$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**练习 31.3 解答。** $x,y$ 在 $M$ 上都幂零，倒置任一个后即为零，所以 $H^0_{\mathfrak m}(M)=M$、其余次数为零。由正则序列 $x^2,y^3$ 的 Koszul 分解，最后一项是 $S(-5)$；施加 $\underline{\operatorname{Hom}}_S(-,S(-2))$ 后顶次余核为 $S(3)/(x^2,y^3)S(3)=M(3)$。配对取两个多项式之积中 $xy^2$ 的系数。对 $x^iy^j$（$0\le i\le1,0\le j\le2$），只有 $x^{1-i}y^{2-j}$ 与它配对为一，说明配对完美。二者的普通次数和为三，把第二个因子置于 $M(3)$ 后，其分次配对次数和为零，正好解释局部对偶中的平移。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**练习 31.4 解答。** 令 $\omega=S(-2)$。$k$ 的两个坐标所成 Koszul 分解给 $\underline{\operatorname{Ext}}^0(k,\omega)=\underline{\operatorname{Ext}}^1(k,\omega)=0$、$\underline{\operatorname{Ext}}^2(k,\omega)=k$（在零次），更高全零。对 $S$，只有 $\underline{\operatorname{Hom}}(S,\omega)=\omega$。长正合列于是给
$$
\underline{\operatorname{Hom}}(M,\omega)=\omega,\qquad
\underline{\operatorname{Ext}}^1(M,\omega)=k,\qquad
\underline{\operatorname{Ext}}^q(M,\omega)=0\quad(q\ge2).
$$
由 (31.2) 它们分别对偶于 $H^2_{\mathfrak m}(M)=E$、$H^1_{\mathfrak m}(M)=k$ 与其余为零的局部上同调，恰为练习 30.4 的计算。Ext 零次对应局部上同调第二次，不是第零次。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**练习 31.5 解答。** 方程次数二与变量数相同，所以 $\underline{\operatorname{Ext}}^1(M,S(-2))=M$（不平移），其他 Ext 消失。直接计算时，$M_x=k[x,x^{-1}]$、$M_y=k[y,y^{-1}]$，$M_{xy}=0$。零次微分是把多项式的两轴限制并排放入这两项；$M$ 可唯一写成共同常数加两轴的正次幂，故该微分单射。第一上同调的基可以取
$$
e=[(1,0)]= -[(0,1)],\qquad
p_j=[(x^{-j},0)],\quad q_j=-[(0,y^{-j})]\quad(j\ge1).
$$
第一个在零次，后两串在 $-j$ 次；所有正次幂已在微分像中。乘法给 $x p_1=e,\ y q_1=e$，更大的 $j$ 各向下平移一格，交叉方向乘法为零。对偶中 $e$ 的坐标泛函生成整个模：乘 $x^j$、$y^j$ 分别读出 $p_j,q_j$ 的系数，混合乘积为零。这就直接得到无平移的分次模 $k[x,y]/(xy)$，与 Ext 侧吻合。

</div>

## 第三十二章

[返回章末习题](32_artin_rees_and_exact_completion.md#习题)

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**练习 32.1 解答。** 在主理想环 $k[x]$，$J_n=(x^{\max(n,s)})$，而 $I^nN=(x^{n+s})$。给定 $c=s$，对 $n\ge s$ 有 $I^{n-s}J_s=(x^{n-s+s})=(x^n)=J_n$。若 $c<s$，取 $n=s$，右边是 $(x^{2s-c})$，真包含在 $J_s=(x^s)$ 中，故更小的 $c$ 不可用。以 $x^s$ 为 $N$ 的自由生成元，把 $N$ 认作 $A$ 后，其完备化为 $k[[x]]$；原包含 $N\to M$ 对应乘 $x^s$，故在完备环内的像为 $x^s k[[x]]$。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**练习 32.2 解答。** 由于 $I^dM=0$，所有 $n\ge d$ 的商 $M/I^nM$ 都是 $M$，过渡映射为恒等。一份兼容列因此恰由某个 $m\in M$ 决定，在较低阶只取 $m$ 的相应同余类，所以自然映射是同构。子模 $N$ 和商模 $P$ 也都被 $I^d$ 消去；对同一批高阶索引，整个列已经稳定为原来的短正合列。三个完备化分别与原三项自然同一，故无需额外控制两种过滤。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**练习 32.3 解答。** $M$ 上乘 $x$ 可逆，所以 $I^nM=M$，$\widehat M=0$。在商 $P$ 上，乘 $x$ 仍满：$u+N=x(x^{-1}u+N)$，故 $I^nP=P$，$\widehat P=0$。但 $\widehat N=k[[x]]$，非零，原单射完备后成为零映射。这里 $J_n=N\cap I^nM=N$ 对所有 $n$ 成立，而 $I^nN=x^n A$ 对 $n\ge1$ 是真子模；任何固定 $c$ 都不能给出 $J_{n+c}\subseteq I^nN$。底环仍是 Noether 环，失败在于 $M$ 不是有限 $A$ 模。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**练习 32.4 解答。** 试提升降到第 1 阶为 $(3,1)$，与已选 $(2,1)$ 的差为 $(1,0)$，在 $N/(xN)$ 中。把该差提升为 $N/x^2N$ 中的 $(1,0)$ 后减掉，得到 $(2+x,1+x)\bmod x^2$。它降到 $(2,1)\bmod x$，且第二坐标仍是 $p_2$。也可把差提升为 $(1+x,0)$，因为附加的 $(x,0)$ 降到第 1 阶为零；这次纠正得到 $(2,1+x)\bmod x^2$。两个可用结果不必一致。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**练习 32.5 解答。** $I^2=I$，故 $\bigcap_{n\ge1}I^nA=I\ne0$。所有第 $n\ge1$ 阶商都是 $A/I\cong k$（第二坐标），过渡恒等，因此 $\widehat M\cong k$，自然映射是第二坐标投影，核为 $I$。$A$ 的两个极大理想为 $k\times0$ 与 $0\times k$，它们的交为零；非零理想 $I$ 不包含在 Jacobson 根中。此例 $N=IN$ 的确可能非零，不能使用推论 32.3 中的 Nakayama 步骤。

</div>

## 第三十三章

[返回章末习题](33_completion_and_faithfully_flat_base_change.md#习题)

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**练习 33.1 解答。** $A/(x^s)$ 被 $I^s$ 消去，故其完备化为自身；按换底公式，它也就是 $k[[x]]/(x^s)$，每项唯一截为次数小于 $s$ 的多项式。$A/(x-1)$ 中 $x=1$，所以 $I$ 作用为单位理想，所有截断为零，完备化为零。在 $k[[x]]$ 中，$x-1$ 的逆为 $-(1+x+x^2+\cdots)$，故相应商也为零。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**练习 33.2 解答。** 由换底公式 $\widehat M=k[[x,y]]/(xy)$。一项 $x^iy^j$ 若 $i,j\ge1$ 就被 $(xy)$ 杀掉；反之所有只含这类混合项的形式级数都能整体提出一个 $xy$。所以只留下共同的常数项、纯 $x$ 正次项和纯 $y$ 正次项，分别为 $a,xF(x),yG(y)$，其系数互不重叠，故写法唯一。再模 $(x,y)^n$ 后，只剩 $1,x,\ldots,x^{n-1},y,\ldots,y^{n-1}$，维数 $1+2(n-1)=2n-1$。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**练习 33.3 解答。** 用 §33.3 的替换 $u=y-x^2$，商变为 $k[[x,u]]/(u,x^3)\cong k[[x]]/(x^3)$，以 $1,x,x^2$ 为基。$x^2$ 在此商非零；$y$ 等于 $x^2$ 的像，故 $y^2$ 等于已被消去的 $x^4$ 的像。局部环 $A$ 的完备理想是其极大理想，故推论 33.3 的收缩适用：原环中 $x^2\notin J$，而 $y^2\in J$。后一条也可用 $y^2=(y-x^2)(y+x^2)+x\cdot x^3$ 直接验证。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**练习 33.4 解答。** 因 $\gcd(d,p^n)=1$，每个 $\mathbb Z/p^n$ 中 $d$ 都有唯一的逆；降阶后仍为 $d$ 的逆，因唯一性这些逆组成一份兼容列，即 $\widehat A$ 中的逆。故 $\mathbb Z/d$ 换底为 $\widehat A/d\widehat A=0$；也可以在每个截断中用 $(p)$ 生成单位理想得到。$\mathbb Z/p^s$ 则被 $I^s$ 消去，完备化仍是 $\mathbb Z/p^s$。由定理 33.2，映射平坦但不忠实，因为它杀掉了非零模 $\mathbb Z/d$。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**练习 33.5 解答。** 第 $n+1$ 阶的和只比第 $n$ 阶多出 $x^n e_n$，降到模 $x^n$ 便归零，所以 $(v_n)_n$ 相容。由于张量与直和交换，$\widehat A\otimes_A M$ 是 $\bigoplus_{j\ge0}\widehat A e_j$，任何元素只有有限多个非零坐标。对任意 $j$，在阶数 $n>j$ 读 $v_n$ 的第 $j$ 坐标是非零的 $x^j\bmod x^n$，故这份兼容列的每个坐标都非零。它不是有限支撑元素的像，式（33.1）在此不满。各阶有限支撑的位置可以随阶数增长，正是这个反例的要点。

</div>

## 第三十四章

[返回章末习题](34_regular_ideal_graded_ring_and_normal_cone.md#习题)

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解。** $I^m$ 恰由 $x,y$ 总次数至少 $m$ 的单项式张成；模 $I^{m+1}$ 后，只留下 $x,y$ 总次数恰为 $m$ 的那些。因此 $x^{m-j}y^j+I^{m+1}$，$j=0,\ldots,m$，构成 $k[z]$-模的基。乘法送基单项式到同名乘积，给 $\operatorname{gr}_I R=k[z][T_x,T_y]$；法锥是沿整个 $z$ 轴的平凡秩二向量丛，而不是只识别了每一个纤维的维数。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解。** $x$ 在整环 $R$ 上非零因子，模 $x$ 后 $R/(x)=k[y,z]$ 中 $y^2$ 仍非零因子，且 $(x,y^2)$ 是真理想，故为正则序列。由定理，
$$
\operatorname{gr}_I R=(k[y,z]/(y^2))[T,S],
$$
其中 $T$ 对应 $x+I^2$，$S$ 对应 $y^2+I^2$。零次中的 $y$ 是模 $I$ 的系数，平方为零；$y^4+I^3$ 是二次的 $S^2$，在多项式环中非零。也可检查 $I^3$ 中不带 $x$ 的单项式必须有 $y$ 指数至少六，故 $y^4\notin I^3$。差别在于所处的过滤次不同。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解。** $J\subset(x)$，所以左边为 $(x^2)$，右边为 $(x^3)$，二者不等。失败之处是乘 $x$ 在 $R/J$ 上并非单射：$x+J$ 非零，却在乘 $x$ 后为零。若 $xg\in(x^2)$，在多项式整环中消去公因子 $x$ 可得 $g\in(x)$，反向也显然，故 $(J:x)=(x)$。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解。** 次数 $m$ 的纤维为 $(x,y)^{3m}/(x,y)^{3m+1}$，以全部 $x,y$ 总次数 $3m$ 的单项式为基，故维数为 $3m+1$。一次生成元可取 $A_0,A_1,A_2,A_3$ 分别对应 $x^3,x^2y,xy^2,y^3$，它们生成整个三次 Veronese 环：任意总次数 $3m$ 的指数可分配到 $m$ 个总次数三的因子中。由于 $x^3\cdot xy^2=(x^2y)^2$，有 $A_0A_2-A_1^2=0$，这已经说明它不是四个自由生成元的多项式代数。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解。** 若旧的一次坐标为 $T=x+I^2$、$S=y+I^2$，新的一次坐标为 $T'=T+\bar z S,\ S'=S$，其中 $\bar z$ 是 $R/I=k[z]$ 中的像。由二元三角矩阵的行列式为一，亦可显式用 $T=T'-\bar z S',\ S=S'$ 反解，故在整个 $Z$ 上可逆。高次坐标按这一变换作多项式替换，与法向量丛的过渡一致。

</div>

## 第三十五章

[返回章末习题](35_blowup_charts_exceptional_divisor_and_normal_line.md#习题)

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解。** 一个生成元给唯一标准图，环 $R[I/f]$ 是 $R$ 在 $R_f$ 的像，因为唯一的生成比值为 $f/f=1$。乘 $f$ 单射，故 $R\to R_f$ 单射，这张图就是 $\operatorname{Spec}R$ 且吹起映射为恒等。等价地 $\mathcal R_I=R[f s]\simeq R[T]$（$T$ 一次），其 $\operatorname{Proj}$ 也就是 $\operatorname{Spec}R$。按定义，例外除子是原 $V(f)$ 在恒等下的逆像，仍是 $V(f)$，这不意味吹起改变了空间。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解。** $x$ 图为 $k[x,z,v]$，其中 $v=y/x$；$y$ 图为 $k[y,z,w]$，其中 $w=x/y$。在重叠上 $w=v^{-1},\ y=xv$，而 $z$ 保持原样。例外局部环分别为模 $x$、模 $y$ 后的 $k[z,v],k[z,w]$；在重叠上按 $w=v^{-1}$ 粘合，任一侧都不变动 $z$。因此恰是标准射影直线的两张图乘以同一个仿射 $z$ 轴，即 $\mathbf P^1_k\times\mathbf A^1_k$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解。** 余法层是例外理想模其平方。在 $x$ 图用 $x$ 的类作基，在 $y$ 图用 $y$ 的类作基；重叠上后一基为前一基乘 $v=y/x$。在例外直线上用齐次方向 $[a:b]$ 标记，这个过渡正是 $b/a$；$\mathcal O_{\mathbf P^1}(1)$ 的两份标准基 $a,b$ 也有 $b=(b/a)a$ 的过渡。故余法丛为 $\mathcal O(1)$，而法线丛为其对偶 $\mathcal O(-1)$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解。** 在 $x^2$ 图用比值 $xy/x^2=y/x=v$、$y^2/x^2=v^2$，图环仍是 $k[x,v]$。然而 $(x^2,xy,y^2)$ 的像在该图由 $x^2$ 生成，故例外概形的环为 $k[x,v]/(x^2)$。其约化环是 $k[v]$，与吹起 $(x,y)$ 时该图上的例外直线一致；在另一图也如此。非约化结构多留了一重非零的幂零方向，与 $2E$ 预言相符。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解。** 理想 $(x,y)$ 的像为 $(u,uv)=(u)$，由非零因子生成，所以提升存在唯一。在 $x$ 图的环 $k[x,y/x]$ 中，对应 $x\mapsto u,\ y/x\mapsto v$。当 $u=0$ 时，第一图上的方向为 $[1:v]$，并不是原点已知的原坐标。恒送到原点时理想的像为零，不是由一个非零因子生成的可逆理想；因此泛性质不适用。事实上从基域的点恒送原点，可以分别选例外直线上的 $[1:0]$ 或 $[0:1]$ 作为不同提升。

</div>



## 第三十六章

[返回章末习题](36_extended_rees_and_deformation_to_the_normal_cone.md#习题)

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 参数图环是 $k[z,t,u,v]$，其中 $x=tu,\ y=tv$。$x$ 图环是 $k[z,x,a,b]$，其中 $y=xa,\ t=xb$；$y$ 图环是 $k[z,y,c,d]$，其中 $x=yc,\ t=yd$。这些变量间没有额外关系：各图是从相应倒置坐标的多项式环里取由新比值生成的子环，原来的另外两个坐标都由这些变量表示。在参数图和 $x$ 图的重叠上，条件分别为 $u\ne0$ 和 $b\ne0$，过渡为 $b=1/u,\ a=v/u,\ x=tu$；反向为 $u=1/b,\ v=a/b,\ t=xb$。

例外理想各由该图的主坐标 $t,x,y$ 生成，所以三张例外图分别是以 $u,v$、$a,b$、$c,d$ 为相对坐标的仿射平面。因 $(x,y,t)$ 的三个类是 $k[z]$ 上的正则中心的一次坐标，或直接利用上面的比值过渡，这三张图粘成 $Z\times\mathbf P^2_k$。无穷远部分是参数类 $T=0$，为 $Z\times\mathbf P^1_k$；参数图的零纤维是其补集 $Z\times\mathbb A^2_k$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 第一图用 $r=X_1/X_0,\ p=X_2/X_0$，中心为 $p=0$；第二图用 $r'=X_0/X_1,\ q=X_2/X_1$，中心为 $q=0$。形变图分别是 $k[r,t,u]$ 和 $k[r',t,v]$，原坐标满足 $p=tu,\ q=tv$。在重叠地带 $r'=1/r,\ q=p/r$，所以 $v=u/r$。因为过渡等式已经在总空间的环内成立，令 $t=0$ 后仍然如此。

对 $\mathcal O_Z(1)$ 用齐次坐标 $X_0$ 和 $X_1$ 作两个局部标架。第二个标架是第一个的 $r$ 倍，一根向量在第二标架的坐标应是第一坐标的 $1/r$ 倍。故法锥是 $\mathcal O_Z(1)$ 的总空间，而不是其对偶。零截面是第一图的 $u=0$ 和第二图的 $v=0$；这两个方程在重叠处定义同一截面。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 记 $\mathfrak m=(x,y)$。把 (36.3) 的底 $R/I$ 再换到 $R/\mathfrak m=k$，$\operatorname{gr}_I R$ 的第 $n$ 层变成
$$
I^n/(I^{n+1}+\mathfrak m I^n)=\mathfrak m^{2n}/\mathfrak m^{2n+1}.
$$
其基是所有恰好总次数 $2n$ 的二元单项式的类，乘法是单项式乘法。把 $A,B,C$ 分别送到 $x^2,xy,y^2$ 的类，得到 $k[A,B,C]/(B^2-AC)$：任何偶总次数的单项式可用这三元表示；纸面上把 $B$ 的指数约到 $0$ 或 $1$ 后，剩下的单项式送到相互不同的 $x,y$ 单项式，故没有别的关系。

加上一次变量 $T$，取 $\operatorname{Proj}$ 得 $\mathbf P^3_k$ 中的二次锥 $B^2=AC$，顶点为 $[0:0:0:1]$。平面 $T=0$ 中的二次曲线由 $A\ne0$ 与 $C\ne0$ 两图覆盖；否则 $B$ 也必落入齐次素理想。前一图用 $B/A$，后一图用 $B/C$，而斜率在重叠上互为倒数。故无穷远曲线是 $\mathbf P^1_k$，同构对应于 $[x:y]\mapsto[x^2:xy:y^2]$。这只计算了约化原点上的纤维，并没有删除原底环 $R/I$ 中的幂零信息。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 写 $u=x/t$，则 $D(R,I)=k[t,u]$，原来的 $R$ 坐标 $x$ 映到 $tu$。普通换底给出
$$
D(R,I)\otimes_R R/(x)=k[t,u]/(tu).
$$
若先做换底，中心理想变为零，形变环是 $D(k,0)=k[t]$。自然环满射 $k[t,u]/(tu)\to k[t]$ 令 $u=0$，反向给出题目所求的闭嵌入。前者的特殊纤维是 $k[u]$，后者的特殊纤维是 $k$，所以它们不可能作为参数上的族同构。这个例子并不否定原族对 $k[t]$ 的平坦性；换底所用的是另一个底环 $R$。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 环自同构固定 $R$，把 $t$ 变为 $\lambda t$，送 $f/t$ 到 $\lambda^{-1}f/t$。中心理想 $(I,t)$ 的每个幂都不变，所以它诱导吹起的自同构。它在 $D(R,I)$ 内将 $f t^{-n}$ 送到 $\lambda^{-n}f t^{-n}$。在参数图零纤维上，这就是法锥 $n$ 次函数乘 $\lambda^{-n}$。次数零不变，正次数项经零截面增广后原本就为零，因此零截面被固定。

在整个例外除子的齐次环 $(\operatorname{gr}_I R)[T]$ 中，描述是固定 $\operatorname{gr}_I R$ 的原有齐次元素而把 $T$ 送到 $\lambda T$。故在 $D_+(T)$ 上 $f/T^n$ 被乘 $\lambda^{-n}$，与上一段相符；在 $T=0$ 的商分次环上，诱导映射就是恒等。这证明无穷远的概形本身被固定。

</div>

## 第三十七章

[返回章末习题](37_rees_closures_initial_ideals_and_strict_transforms.md#习题)

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** 最低次齐次项是 $y^2$，由第十八章的主理想公式，仿射切锥为 $\operatorname{Spec}k[u,v]/(v^2)$。在 $x$ 图中用 $y=x\eta$，代入给 $x^2(\eta^2-x^2)=0$。约分后的商是自由的 $k[x]$ 模，基为 $1,\eta$，乘 $x$ 无核，故严格变换的方程是 $\eta^2-x^2=0$。与例外方程 $x=0$ 联立，得到 $k[\eta]/(\eta^2)$，在一个方向上长度为二。

在 $y$ 图中用 $x=y\xi$ 得 $y^2(1-y^2\xi^4)=0$。因 $k[y,\xi]/(1-y^2\xi^4)$ 中 $y$ 是单位（逆为 $y\xi^4$），其严格变换方程为 $1-y^2\xi^4=0$，与 $y=0$ 无交点。原曲线有不同的两条分支 $y=x^2$ 和 $y=-x^2$，它们的切线同为 $y=0$。在 $x$ 图中严格变换的分支为 $\eta=x$ 和 $\eta=-x$，仍通过同一个例外点，所以分支条数不等于切方向的个数。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** 参数图为 $k[t,z,u]$，其中 $x=tu$。普通逆像理想为 $(tzu,t^2u^2)$。倒置 $t$ 后它变成 $(zu,u^2)$，后一个理想的商是 $k[t]\otimes_k k[z,u]/(zu,u^2)$。在最后这个环中 $t$ 是独立多项式变量，所以它的乘法是单射。根据饱和公式，闭包的理想就准确等于 $(zu,u^2)$。

闭包的零参数纤维沿 $z$ 轴的环为 $k[z,u]/(zu,u^2)$；在 $z\ne0$ 时 $u=0$，而在 $z=0$ 上纤维是保持 $u^2=0$ 的双点。普通逆像中 $zu$ 被 $t$ 杀死，但模 $t$ 后它是 $k[z,u]$ 的非零单项式。故 $zu$ 是所求非零挠元。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 若是概形论包含，则 $\bar I=0$，所以 $D(R/J,\bar I)=(R/J)[t]$；特殊纤维是 $Y$ 本身，且在 $C_Z X$ 内落在零截面上。严格变换却为空，因为 $Y\setminus Z$ 是空开子概形。也可看出 $\bar I$ 的普通 Rees 代数没有正次数，故相对 $\operatorname{Proj}$ 为空。

只要 $|Y|\subseteq |Z|$，同样有 $Y\setminus Z=\varnothing$，所以严格变换仍为空。图上每个 $\bar f$ 都属于幂零根，倒置以后得到零环，也给出相同的结论。但这时 $\bar I$ 未必为零，不能断言形变恒定。比如取 $R=k[x]$、$I=(x^2)$、$J=(x^3)$；在 $\bar R=k[x]/(x^3)$ 中，$\bar I=(\bar x^2)$ 非零且平方为零。零纤维的零次部分是 $k[x]/(x^2)$，一次部分由 $\bar x^2$ 的类生成，乘 $x$ 杀死它。原环里 $\bar x^2\ne0$，而零纤维的极大理想的平方已经为零；这两个环不同构。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** 由定理 37.1，条件是 $(a)\cap I^n=a I^n$ 对每个 $n\ge1$ 成立。若 $ar\in I^n$，按此等式写 $ar=as$（$s\in I^n$），则 $a$ 的正则性给 $r=s\in I^n$。反之，若乘 $a$ 在 $R/I^n$ 上单射，$ar\in I^n$ 即迫使 $r\in I^n$，所需交等式成立。若乘 $a$ 在 $\operatorname{gr}_I R$ 的每个次数都单射，那么从 $ar\in I^n$ 开始，$r$ 的第 $0$ 层类被 $a$ 杀死，故 $r\in I$；接着 $r$ 的第 $1$ 层也被杀死，得到 $r\in I^2$；如此有限次推出 $r\in I^n$，不需要假设 $\bigcap_n I^n=0$。

在 $k[x,z]/(x^n)$ 中，$z$ 是独立多项式变量，故乘 $z$ 单射，普通逆像平坦。$a=x$ 则连在 $R/I$ 上也不是单射，此时普通逆像不平坦；参数图中这正表现为关系 $tu=0$ 产生的非零挠元 $u$。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 在 $x$ 图中用 $y=x\eta$，普通逆像仍由 $x^2=0$ 定义。倒置 $x$ 后这个理想变为单位理想，故饱和是整个图环，严格变换在该图为空。在 $y$ 图中用 $x=y\xi$，普通逆像是 $y^2\xi^2=0$；倒置 $y$ 后得到 $\xi^2=0$。$k[y,\xi]/(\xi^2)$ 对 $k[y]$ 有自由基 $1,\xi$，因此乘 $y$ 没有核，严格变换准确由 $\xi^2=0$ 定义。与 $y=0$ 相交得到 $k[\xi]/(\xi^2)$，仍是长度二的点。

在 $y\ne0$ 的开集上，$\xi$ 已是非零的平方零元；收缩理想只会杀掉局部化时消失的部分，不能杀掉这个仍看得见的元。所以概形论闭包保留双线的幂零结构，没有替换成约化闭包。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1** 三个生成元的坐标和都为偶，且 $(2,0),(1,1)$ 已生成所有坐标和为偶的整数对（可用 $(0,2)=2(1,1)-(2,0)$）。所以 $L=\{(a,b)\in\mathbb Z^2:a+b\text{ 为偶}\}$，锥是第一象限。锥中这样的格点要么两坐标皆偶，直接用两轴生成元；要么两坐标皆奇，先减去 $(1,1)$ 再用两轴生成元。因此已饱和，环在自身分式域正规。若 $x=f/g$（$f,g$ 均在此环，$g\ne0$），则 $xg$ 的每个指数的坐标和都是奇数，不可能等于支撑全为偶数的非零 $f$；故 $x$ 不在原分式域。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2** 指数群为 $\mathbb Z$，因 $2\cdot3-5=1$；锥是非负实轴。$0$ 到 $7$ 中遗漏 $1,2,4,7$，而 $8,9,10$ 分别由 $3+5,3+3+3,5+5$ 得到。任何更大指数可从这三者之一加若干个 $3$，故没有别的遗漏。饱和为 $\mathbb Z_{\ge0}$，归一化为 $k[t]$。按指数除以三余 $0,1,2$，可见 $1,t,t^2$ 生成该有限模。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3** 有 $x=(xy)/y$，所以是原环 $k[x^2,y,xy]$ 的分式；满足首一关系 $T^2-x^2=0$，故整。若 $(1,0)\in S$，第二次坐标为零迫使只能用 $(2,0)$，不可能生成奇数的第一坐标，所以 $x$ 本身不在原环。由 $x,y$ 已为原分式中的单项式，指数格是 $\mathbb Z^2$，锥是第一象限，归一化为 $k[x,y]$。任一单项式的 $x$ 次数是偶数时在 $k[x^2,y]$ 内，奇数时为 $x$ 乘其中一项，因此 $1,x$ 给有限模生成集。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4** 以第二坐标为 $\ell$，每个原环非零元素的最低权都非负。$f=y^{-1}+x^2$ 的最低权为 $-1$，其 $r$ 次幂的最低权为 $-r$（最低项 $(y^{-1})^r$ 不为零）。在任何首一关系 $f^r+\sum_{j<r}a_j f^j=0$ 中，其他非零项权至少 $-j>-r$，都不能消去它的最低项，所以首一关系不存在。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5** 两个 $(1,2)$ 相加再减 $(2,0)$ 给 $(0,4)$，再减 $(0,3)$ 给 $(0,1)$；从 $(1,2)$ 再减两个 $(0,1)$ 给 $(1,0)$，所以 $L=\mathbb Z^2$。两个轴方向已在锥里，故归一化为 $k[x,y]$。将任意非负指数 $(a,b)$ 写成 $(2p+i,3q+j)$，其中 $0\le i<2,0\le j<3$。$x^{2p}y^{3q}$ 在原环中，故六项 $x^iy^j$（上述余数范围）足以生成归一化模。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1** 指数锥的面由坐标轴子集张成，因此共有 $2^3=8$ 个；维数 $0,1,2,3$ 的轨道数依次为 $1,3,3,1$。$x,z$ 均非零而 $y=0$ 的轨道闭包是坐标平面 $y=0$，它还包含只剩 $x$ 非零、只剩 $z$ 非零和三者全零的轨道。闭包不允许 $y$ 重新成为非零。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2** 面是零面、两条边射线以及整锥，轨道维数分别为 $0,1,1,2$。锥内格点恰为 $(m,b)$ 满足 $m\ge0,\,0\le b\le3m$；第一坐标为一的四个是不可分解元素，若 $m\ge2$，可把 $b$ 分在 $m$ 个至多为三、非负的整数中而分解。故固定点切维数四，概形维数二，固定点不光滑。该环由整个锥内格点构造，所以正规；这两种性质并不相同。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3** 下侧射线沿 $(1,0)$，只保留 $a_0$ 的幂；每个含 $a_1,a_2,a_3$ 的单项式都偏离该射线，而所有锥内指数可由四个生成元组合。所以闭包理想为 $(a_1,a_2,a_3)$，商为 $k[a_0]$。上侧射线沿 $(1,3)$，只保留 $a_3$ 的幂，同理理想为 $(a_0,a_1,a_2)$，商为 $k[a_3]$。幸存指数逐次成非负倍数，各不相同，故没有单变量的额外关系。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4** 令两点在 $\chi^{(2,0)}$ 上分别取 $1,-1$，所有第二坐标大于零的单项式都取零；这两个取值均保持乘法，且支撑都是由 $(2,0)$ 生成的射线单子。实环面元素由其在 $(1,0),(0,1)$ 上的值 $(a,b)\in(\mathbb R^\times)^2$ 决定，作用在 $\chi^{(2,0)}$ 上的因子是 $a^2>0$，所以不能把 $1$ 变成 $-1$。这里支撑生成的子格为 $2\mathbb Z\times\{0\}$，不是原始子格，因为它含 $(2,0)$ 却不含 $(1,0)$；相对取值 $-1$ 不能沿这份包含延拓成实数域上的群同态。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5** 点总满足 $x\ne0$。若 $y\ne0$，可分别缩放到 $(1,1)$；若 $y=0$，可缩放到 $(1,0)$，所以只有这两个轨道。两者中的 $x$ 都能被任意非零标量改变，在几何环面意义下没有固定点。锥为 $\mathbb R\times\mathbb R_{\ge0}$，拥有下方整条直线作为一个面，另一个面是整锥；没有零面，因为 $(1,0)$ 和 $(-1,0)$ 的和为零却都不在 $\{0\}$ 中。因而恰与面轨道对应一致，不能在含直线的锥里误用尖锥的固定点判据。

</div>

## 第四十章

### 射线赋值与 Cartier 数据

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 三个配对依次是 $2\cdot3-3\cdot2=0$、$0$、$-2+3=1$，故最小值为零。前两个不同指数之差 $(3,-2)$ 在 $v^\perp\cap M$ 中非零；限制到边界图的 Laurent 环面，首项是两个不同的 Laurent 单项式之和，不能抵消。这个检验是在边界泛点做的，并非把环面坐标都设为一作点值计算。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** 令数据为 $(s,t)$。方程 $s=-a$、$s+3t=-b$ 给出 $t=(a-b)/3$。因此整性等价于 $3\mid a-b$，最小正倍数为 $3/\gcd(3,a-b)$。当 $(a,b)=(1,3)$，数据为 $(-1,-2/3)$，最小倍数为三；三倍除子的整数据为 $(-3,-2)$，其局部方程是字符 $\chi^{(3,2)}$，沿两边的阶恰为 $3,9$。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** 两图的数据是 $(0,-d)$ 和 $(-d,0)$，所以局部方程为 $y^d$ 和 $x^d$。它们的比值可取 $(x/y)^d$，在重叠图是单位，因为配对在公共射线 $(1,1)$ 上为零。若 $d=-2$，方程 $y^{-2}$ 或 $x^{-2}$ 是有理函数，有二阶极点，所以这是 Cartier 除子但不是有效除子。此时 $\mathcal O(D)$ 的生成元分别是 $y^2,x^2$，与除子方程互为倒数。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** 对 $(1,0),(0,1)$ 张成的锥，两个坐标都为零。对 $(0,1),(-1,-1)$，第二坐标为零而负坐标和为 $-d$，得到 $(d,0)$。对 $(-1,-1),(1,0)$，第一坐标为零而负坐标和为 $-d$，得到 $(0,d)$。在每条共有射线上，两旁公式的值一致，所以确为分段线性支撑函数；这一步不要求 $d$ 非负。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 取 $m_0=(0,1)$，即字符 $y$。公共面上的对偶条件只要求第一坐标非负，第二坐标可以是任意整数，故对应图为 $\operatorname{Spec}k[x,y^{\pm1}]$。字符 $\chi^{(2,-1)}=x^2/y$ 在此环中，但指数第二坐标为负，不属于 $k[x,y]$；也可从它在第二坐标射线上的阶为 $-1$ 直接检验。这个射线除子已被所取开图删去。

</div>

## 第四十一章

### 截面多面体与格点

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** 四个不等式给 $0\le u_1\le d_1,0\le u_2\le d_2$。若两系数非负，各极大象限的 Cartier 数据是矩形四个角（可能重合），因而线丛全局生成；截面维数为 $(d_1+1)(d_2+1)$。若任一系数为负，相应上下界冲突，多面体为空，截面维数零，自然不能生成非零秩一线丛。这里乘法来自两个坐标可独立选择整数。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 旧射线给 $u_1,u_2\ge0$ 及 $u_1+u_2\le0$，新射线给 $u_1+u_2\ge-1$。因此 $P_E=\{(0,0)\}$。在 $(1,0),(1,1)$ 的锥，局部数据是 $(0,-1)$，不在该多面体内，所以线丛不全局生成。唯一基截面作为有理函数是 $1$；作为 $\mathcal O(E)$ 的截面，它的零除子是 $\operatorname{div}(1)+E=E$，也直接看出它在例外曲线上失去生成性。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 新系数为 $a_\rho+\langle w,v_\rho\rangle$，因此判定 $m\in P_{D'}$ 的不等式与判定 $m+w\in P_D$ 完全相同。故 $P_{D'}=P_D-w$，把 $D$ 的基截面 $\chi^m$ 送到 $D'$ 的基截面 $\chi^{m-w}$ 即得双射。因为 $w\in M$，平移不改变格点数；在层的语言中，这个映射就是乘上有理字符 $\chi^{-w}$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 对 $z=1,2$，取第四顶点的系数 $z/3$，取 $e_1,e_2$ 的系数都为 $1-z/3$，得到 $(1,1,z)$。三个系数的和为 $2-z/3\le2$，故在 $2P$。一次格点只有四个顶点，第三坐标要么是零、要么是三，两者相加不可能等于一或二。整闭性依旧成立，因为截面环按定义包含锥里的**全部**格点；不由一次生成只说一次元素生成的子代数更小，遗漏上述两个二次单项式。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 不等式相加先得 $P_D+P_E\subseteq P_{D+E}$。各极大锥的 Cartier 数据相加是 $D+E$ 的数据，且落在左边，故 $D+E$ 全局生成。对任一方向 $v$，取含 $v$ 的极大锥 $\sigma$。在左边的最小值为两个最小值之和，即 $\langle m_\sigma(D)+m_\sigma(E),v\rangle$；由式 (41.3)，这也正是右边的最小值。两个紧凸集各方向的最小值相同，故相等。这里存在的是实向量分解，论证没有证明某个格点一定能拆成两个格点。

</div>

## 第四十二章

### 按权拆开环面 Čech 复形

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** 设权为 $m\in\mathbb Z$。两图的好条件是 $m\ge0$ 和 $m\le d$，交图是环面，总有此权。两图都好时，Čech 复形为 $k^2\to k$，映射取差，给一维 $H^0$；仅一图好时是 $k\to k$ 的同构，无上同调；都坏时是 $0\to k$，给一维 $H^1$。故前者权是 $0\le m\le d$，后者权是 $d<m<0$，没有别的权或次数。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 三射线都坏时 $x,y<0$、$x+y>-5$，即 $(-x,-y)$ 为两个正整数且和至多四。全部权是 $(-1,-1),(-1,-2),(-2,-1),(-1,-3),(-2,-2),(-3,-1)$，每个在 $H^2$ 中一维。若只有两条坏射线，坏面是两条相连的边，不形成圈；其第一约化上同调为零，所以相对次数二也为零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 两个区间分别是 $0\le x\le-2$ 与 $0\le y\le0$，前者为空，所以无 $H^0$。要让坏边恰是第一轴的一对相对边，须同时有 $x<0,x>-2$，即 $x=-1$；第二轴两边都好则须 $y=0$。第二轴一对不可能同时坏，故不能造成另一类 $H^1$。也不能四边同时坏，因此唯一非零的是 $H^1$ 在 $(-1,0)$ 权的一维。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 三个坏边已经覆盖四个顶点，所以相对次数零为零；四顶点全单纯形有六个边、四个三角面、一个三维面，扣掉三个坏边后，各次数维数为 $0,3,4,1$。坏面三条边是一条连通路径，其约化上同调为零；全单纯形可缩，所以全部相对群为零。这里许多好三角面都被微分配对抵消，数相对链群维数不能代替计算上同调。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** 八个极大锥用三坐标的符号三元组编号。某条射线固定一个坐标的符号，恰有四个锥含它，所以给一个四顶点单纯形。相反符号的同坐标射线所对应的单纯形不交；选择两个不同坐标给两顶点交，选择三个不同坐标给一点交。因此每个非空交均可缩，交的神经是八面体边界：六顶点分成三对，每面最多从一对取一顶点。按有限单纯子复形覆盖的神经引理，坏面与该神经同调相同。具体地，也可用交集单纯链的双复形：按覆盖指标先取同调，每个被覆盖的单纯形对应全部含它的指标组成的单纯形，只留下并集的链；按单纯链次数先取同调，每个非空交只留下 $H_0$，恰给神经的链。八面体边界与立方体边界都是二球，约化上同调仅在次数二一维，故原权仅有次数三的一维上同调。

</div>

## 第四十三章

### 一点吹起的线丛上同调

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**解 43.1。** 好权的总次数为 $2$ 或 $3$，各给三、四个，所以 $h^0=7$。式 (43.2) 无相对坏边能留下权，且 $H^2=0$，故其余次数全为零。独立地，三次齐次多项式空间有十维，在点消失至少二阶要去掉局部展开的常数项及两个一次项，共三个独立条件，剩七维。独立性可直接用齐次化的 $1,x,y$ 单项式检验。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**解 43.2。** 两者都没有满足 $m\le s\le2$ 的权，故 $h^0=0$，且 $h^2=0$。当 $m=3$ 时，$2<s<3$ 没有整数，所以 $h^1=0$；当 $m=4$ 时，唯一可能的和为 $s=3$，权为 $(3,0),(2,1),(1,2),(0,3)$，各一维。$m>d$ 只排除了截面；到 $m>d+1$ 才有总次数处在严格开区间中的额外条件。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**解 43.3。** 由第一种相对坏边，两个权坐标为负且和至少 $-4$，故权是 $(-1,-1),(-1,-2),(-2,-1),(-1,-3),(-2,-2),(-3,-1)$，各给一维。取 $\ell=0$ 时 $h^1=0$，沿式 (43.5) 依次加 $\ell=1,2,3,4$，新增的维数为 $0,1,2,3$，合计六。这里每一步右项无 $H^0$ 且前一层无 $H^2$，故新增维数确等于 $H^1(\mathcal O_E(-\ell))$，不是仅有上界。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**解 43.4。** 按非负整数 $s$ 把两个和逐项相减。$h^0-h^1$ 中 $s+1$ 的系数为 $\mathbf1_{\{m\le s\le d\}}-\mathbf1_{\{d<s<m\}}$，等于 $\mathbf1_{\{s\le d\}}-\mathbf1_{\{s<m\}}$。因为 $h^2=0$，对 $s$ 求和得到 $(d+1)(d+2)/2-m(m+1)/2$。当 $m$ 过大时这个数可为负，记录的是 $-h^1$，不是「负的截面数」；$h^0$ 在 $m>d$ 时为零。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**解 43.5。** 四边都坏要求 $x,y<0$ 且 $-5<x+y<-2$，故和为 $-4$ 或 $-3$。权为 $(-1,-3),(-2,-2),(-3,-1),(-1,-2),(-2,-1)$，各在 $H^2$ 中一维。此时 $D=-5H+2E$，所以 $K_X-D=2H-E$；Serre 对偶比较的是 $H^0(X,\mathcal O(2H-E))$。它的好权总次数为一、二，共 $2+3=5$，与前面五个二次上同调权的总数相符。对偶若要比较逐权，还须连同典范层的环面线性化，本题只比较维数。

</div>

## 第四十四章题解

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

射线矩阵的映射为
$$
 \nu(m_1,m_2)=(m_1,2m_1+5m_2).
$$
于是 $\mathbb Z^2$ 到 $\mathbb Z/5\mathbb Z$ 的映射 $(a_1,a_2)\mapsto a_2-2a_1\bmod5$ 的核恰为 $\nu(M)$，并且满射，所以类群为 $\mathbb Z/5\mathbb Z$。Cartier 方程 $m_1=-a_1,\ 2m_1+5m_2=-a_2$ 给 $m_2=(2a_1-a_2)/5$，整数解的条件正是 $5\mid(2a_1-a_2)$。第二射线除子 $(0,1)$ 映到一，是五阶生成元；其最小正 Cartier 倍数为五，因为 $-(a_2)$ 必能为五整除。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

按题设射线顺序，$\nu(a,b)=(a,b,-a,-b)$。所以主除子关系为 $D_1-D_3=0$ 与 $D_2-D_4=0$，不存在其它独立关系。映射
$$
 (a_1,a_2,a_3,a_4)\longmapsto(a_1+a_3,a_2+a_4)
$$
满射到 $\mathbb Z^2$ 且核恰为 $\nu(M)$，故类群为 $\mathbb Z^2$，可选 $[D_1],[D_2]$ 为自由基。各极大锥的相邻两条射线构成整数基，所以每个 Weil 除子均 Cartier，Picard 群同为 $\mathbb Z^2$。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

记四条射线为 $v_1,v_2,v_3,v_4$。它们满足非零整数关系
$$
 v_1+v_3-v_2-v_4=0.
$$
取 $D=D_1$，即射线系数 $(1,0,0,0)$。若某个正整数倍 $dD$ 为 Cartier，则在该锥上存在 $m\in M$ 满足 $\langle m,v_1\rangle=-d$，其余三个值均为零。将它作用于上述关系便给 $-d=0$，矛盾。故 $D$ 没有任何正 Cartier 倍数，该仿射环面概形并非有理因子化。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

按 $H=[D_4],E=[D_2]$，有 $[D_1]=[D_3]=H-E$。所以任意整数系数除子的类为
$$
 (a_1+a_3+a_4)H+(a_2-a_1-a_3)E;
$$
坐标即 $(a_1+a_3+a_4,\ a_2-a_1-a_3)$。第一个主除子生成元 $(1,1,0,-1)$ 的坐标为 $(1-1,1-1)=(0,0)$，第二个 $(0,1,1,-1)$ 的坐标也为 $(1-1,1-1)=(0,0)$，所以公式确实消去了两条主除子关系。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

射线矩阵 $V$ 为满秩整数方阵（若按列写射线，则 $\nu$ 的矩阵为 $V^{\mathsf T}$，绝对行列式相同）。故 $\nu(M)$ 在 $\mathbb Z^n$ 的指数为 $|\det V|=d$，类群为阶 $d$ 的有限群。每个类的 $d$ 倍为零；也可从方阵逆的伴随公式看到任何整数右端的 Cartier 方程有分母整除 $d$ 的解，乘 $d$ 得整数解。因此每个 Weil 除子的 $d$ 倍为 Cartier。

但有限群的阶不决定它为循环群。例如三维锥原始射线为 $(1,0,0),(1,2,0),(1,0,2)$，它们独立且在正的第一坐标半空间中形成强凸锥；行矩阵
$$
 \begin{pmatrix}1&0&0\\1&2&0\\1&0&2\end{pmatrix}
$$
行列式为四，逐行减第一行便得到 Smith 形 $\operatorname{diag}(1,2,2)$，故类群为 $(\mathbb Z/2)^2$，不是四阶循环群。

</div>

## 第四十五章题解

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

$\mathbb P^1$ 的射线为 $1,-1$，$\nu(m)=(m,-m)$，故类群为 $\mathbb Z$，两个射线变量 $x_1,x_2$ 都取次数一。两极大锥分别缺少一个变量，故无关理想为 $(x_1,x_2)$，可用开集为 $\mathbb A^2\setminus\{0\}$。正射线图中倒转 $x_2$，零次环为 $k[x_1/x_2]$；负射线图倒转 $x_1$，零次环为 $k[x_2/x_1]$。公共图倒转两变量，令 $t=x_1/x_2$ 后公共环为 $k[t,t^{-1}]$，而另一图的坐标为 $t^{-1}$，即普通射影直线粘合。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

由上一章的类群关系 $[D_1]=[D_3]$、$[D_2]=[D_4]$，选四射线变量的次数为
$$
 \deg x_1=\deg x_3=(1,0),\qquad
 \deg x_2=\deg x_4=(0,1).
$$
倒转 $x_3,x_4$ 后，合法指数满足 $a_1,a_2\ge0$，而 $a_3,a_4\in\mathbb Z$；零次条件为 $a_1+a_3=a_2+a_4=0$。于是每个零次单项式唯一写成
$$
 (x_1/x_3)^{a_1}(x_2/x_4)^{a_2},\qquad a_1,a_2\ge0.
$$
因此零次局部环为 $k[x_1/x_3,x_2/x_4]$，是第一象限的二维仿射平面坐标环。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

次数模三可取 $\deg x=-1,\deg y=1$，零次单项式满足 $a\equiv b\pmod3$。通常总次数 $a+b\le3$ 且不是常数的可能性只有
$$
 xy,\quad x^3,\quad y^3 .
$$
（总次数一无解，总次数二只有 $(1,1)$，总次数三仅有 $(3,0),(0,3)$。）对任意非负且同余的指数，写 $a=3p+r,b=3q+r$，$0\le r<3$，便有 $x^a y^b=(x^3)^p(y^3)^q(xy)^r$，证明三元生成。它们满足唯一确定的主要关系 $x^3y^3=(xy)^3$，按 $0\le r<3$ 的正规式比较指数可得零次环为 $k[A,B,C]/(AB-C^3)$。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

类群坐标中有
$$
 \deg x_1=\deg x_3=(1,-1),\qquad
 \deg x_2=(0,1),\qquad
 \deg x_4=(1,0).
$$
锥内射线 $(1,0),(1,1)$ 的对偶基为 $m_1=(1,-1),m_2=(0,1)$，因为它们分别在两射线上取 $(1,0)$ 与 $(0,1)$。用原始四射线配对计算对应单项式，
$$
 y_1=\frac{x_1}{x_3},\qquad
 y_2=\frac{x_2x_3}{x_4}.
$$
两者次数均为零，锥内变量指数为非负的标准基方向，锥外的负指数也合法（$x_3,x_4$ 已倒转）。根据对偶锥的整数基，所有零次单项式由这两元的非负幂唯一表示，故零次仿射环就是 $k[y_1,y_2]$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

若一组仅支撑在锥外射线上的整数系数给零类，则由类群精确序列它等于 $\nu(m)$。但 $\nu(m)$ 在锥内射线的系数为零，意味着 $\langle m,v_{\rho_i}\rangle=0$ 对构成整数基的每个 $v_{\rho_i}$ 都成立，所以 $m=0$，该组系数全零。这证得锥外类线性无关。

再取任意零次局部单项式，其指数向量恰为唯一的 $\nu(m)$。设锥内指数为 $a_i=\langle m,v_{\rho_i}\rangle\ge0$，因为 $v_{\rho_i}$ 是整数基，$m=\sum_i a_i m_i$（$m_i$ 为对偶基）。由单项式的指数线性相加，它恰为 $\prod_i y_i^{a_i}$。锥内指数确定各 $a_i$，故这一非负幂表达唯一。

</div>

## 第四十六章题解

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

对于 $v_1=(1,0),v_2=(1,1)$，其对偶基为 $m_1=(1,-1),m_2=(0,1)$。格向量 $(2,3)=2m_1+5m_2$，故 $\chi^{(2,3)}=z_1^2z_2^5$，以及
$$
 d\log\chi^{(2,3)}=2\,\frac{dz_1}{z_1}+5\,\frac{dz_2}{z_2}.
$$
两个边界的留数分别为二和五，等于格配对 $(2,3)\cdot v_i$。若底域特征二，整数系数通过 $\mathbb Z\to k$ 取像，因此前一留数为零，后一留数为一；这与特征二中 $d(z^2)=0$ 完全一致。对偶格基本身仍映为两个独立的对数微分基元。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

第一项系数 $z_1z_2$ 可被 $z_1$ 整除，故第一项是普通正则微分 $z_2 dz_1$，沿 $z_1=0$ 的留数为零。第二项系数 $1+z_2$ 在 $z_2=0$ 处限制为一，不被 $z_2$ 整除，所以第二项沿 $z_2=0$ 的留数为一，有一阶极点。由留数核判据，给定对数微分整体不是普通正则微分。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

该扇有四条射线，类群为 $\mathbb Z^2$，故切丛 Euler 序列为
$$
 0\to\mathcal O_X^{\oplus2}\to
    \mathcal O_X(H_1)^{\oplus2}\oplus\mathcal O_X(H_2)^{\oplus2}
    \to T_X\to0.
$$
典范类 $K_X=-2H_1-2H_2$。由总 Chern 类 $(1+H_1)^2(1+H_2)^2$，取一、二次项便得
$$
 c_1(T_X)=2H_1+2H_2,\qquad
 c_2(T_X)=H_1^2+4H_1H_2+H_2^2.
$$
若进一步使用 $\mathbb P^1\times\mathbb P^1$ 的交叉关系 $H_i^2=0$、$\deg H_1H_2=1$，便得到二阶 Chern 数四，以及 $K_X^2=8$。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

四个边界除子之和为 $(H-E)+E+(H-E)+H=3H-E$，故典范除子类 $K_X=-3H+E$。类群自由秩为二，切丛 Euler 序列为
$$
 0\to\mathcal O_X^{\oplus2}\to
 \mathcal O_X(H-E)^{\oplus2}\oplus\mathcal O_X(E)
 \oplus\mathcal O_X(H)\to T_X\to0.
$$
中间项为四个线丛，扣除左侧秩二平凡丛，恰为秩二切丛。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

在光滑极大锥 $\sigma$ 上，锥内射线构成整数基，因此射线格映射投影到锥内坐标是整数同构。类群的每个代表可以唯一减去某个格像向量，使锥内指数全为零，故锥外的射线类组成自由基。锥外除子在这张仿射图上均不出现，$\mathcal O_X(-D_\rho)$ 的对应局部项为整份结构层；它们在类群投影中已经给全部自由基方向，故满射。若锥仅为单纯形但其原始射线不是整数基，投影只在有理数域上可逆，整指数未必能消去，且类群可能出现挠部分。因此锥外射线不能保证生成整类群，普通余切层也未必局部自由，该向量丛序列论证失去必要条件。

</div>

## 第四十七章题解

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

四射线按圆周顺序为标准基及其反向，任一射线的前后相邻射线互为反向，故其和为零。这给四个 $a_i=0$，所以所有四条边界曲线自交均为零。相邻两条交一次，非相邻对交数零，相邻无序对恰四个。于是
$$
 K_X^2=2r-\sum_i a_i=8,\qquad \deg c_2(T_X)=r=4.
$$
这也与由两组纤维除子类得到的 $H_1^2=H_2^2=0$、$\deg H_1H_2=1$ 相符。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

四射线依次为 $(1,0),(0,1),(-1,3),(0,-1)$，相邻射线关系的系数 $a_i$ 依次为 $0,3,0,-3$。所以自交数为 $0,-3,0,3$。反典范交数逐条为 $2-a_i$，即 $2,-1,2,5$。其中第二条曲线上的反典范交数为负一，而 ample 线丛限制到任何完备曲线都必须有严格正度数，所以反典范线丛不可能 ample。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

按插入后的射线，前后邻射线之和分别为
$$
 (-1,-1)+(1,1)=0,\quad
 (1,0)+(0,1)=(1,1),\quad
 (1,1)+(-1,-1)=0,\quad
 (0,1)+(1,0)=-(-1,-1).
$$
因此四个 $a_i$ 依次为 $0,1,0,-1$，四个自交数为 $0,-1,0,1$。射线数增至四，其 $a_i$ 总和为零，得
$K_X^2=2\cdot4-0=8,\ \deg c_2=4$。相较于原射影平面的九和三，分别减一和加一。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

插入新射线 $v_i+v_{i+1}$ 只改变原射线 $v_i,v_{i+1}$ 各自的一个邻射线。任何不与新射线相邻的旧射线，其前后两条邻射线与原来完全相同，因此相邻向量和的系数 $a_j$ 仍为原值。由 $D_j^2=-a_j$，自交保持不变。新射线仅与 $v_i,v_{i+1}$ 相邻，故其对应例外曲线 $E$ 与这两条旧曲线的严格变换各交一次，与其余所有旧不变曲线交数均为零。由于新射线正是两相邻射线之和，新关系系数为一，所以 $E^2=-1$。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

初始 $\mathbb P^2$ 有三条射线，$K^2=9,\ \deg c_2=3$。每进行一次固定点吹起，按射线插入公式，射线数加一、典范类平方减一、二阶 Chern 数加一。因此 $k$ 次后
$$
 r=3+k,\qquad K^2=9-k,\qquad \deg c_2(T_X)=3+k.
$$
其和为 $(9-k)+(3+k)=12$，与所选择的吹起固定点次序无关。这一不变性来自每次局部射线插入的精确增量。

</div>

## 第四十八章题解

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

取三条射线 $(1,0),(0,1),(-1,-1)$，除子系数为 $(0,0,d)$。三个极大锥的局部字符依次为 $(0,0),(d,0),(0,d)$。对正象限锥，锥外射线 $(-1,-1)$ 上局部字符取值零，大于要求值 $-d$；对第二锥 $\langle(0,1),(-1,-1)\rangle$，局部字符在缺失的射线 $(1,0)$ 上取值 $d>0$；第三锥同理在缺失的 $(0,1)$ 上取值 $d>0$。所以 $d>0$ 时各锥的所有锥外不等式严格成立，给 very ample。若 $d=0$，三个局部字符全为零，且都位于 $P_0=\{0\}$，故全局生成；但是锥外也取等，严格性失效，截面映射只是常值。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

四个极大锥的局部字符为矩形四角 $(0,0),(a,0),(a,b),(0,b)$，按锥的方向分配。例如在第一象限锥的局部字符为 $(0,0)$，在两个相反方向的射线上，严格条件分别要求 $0>-a,0>-b$，即 $a,b>0$。其他锥类似变换符号，所需条件相同。因此 $a,b$ 都正时严格支撑，线丛 ample 且 very ample。若其中一个为零，则两个相邻锥的局部字符会重合，不能严格支撑，尽管矩形仍可能是一条线段且线丛全局生成。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

正象限锥的射线基为 $(1,0),(0,1)$，对偶格基也是标准基。相邻的另一个极大锥的局部字符与 $(0,0)$ 之差沿对应对偶基方向，且因严格支撑是正整数倍。因此线段从 $(0,0)$ 延伸至少一个整格步，保证 $(1,0)$ 与 $(0,1)$ 都包含在多面体中。令 $X_m$ 为由格点 $m$ 编号的射影坐标，在 $X_{(0,0)}\ne0$ 的开图上，两个比
$$
 \frac{X_{(1,0)}}{X_{(0,0)}},\qquad
 \frac{X_{(0,1)}}{X_{(0,0)}}
$$
拉回到字符 $\chi^{(1,0)},\chi^{(0,1)}$，这就是该正象限仿射图的两个多项式坐标。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

中间格点一满足 $2\cdot1=0+2$，因此射影坐标满足齐次关系
$$
 X_1^2=X_0X_2.
$$
直接代入 $[1:t:t^2]$ 也可核对。此关系在单项式图像的闭包上成立。若两个顶点坐标 $X_0,X_2$ 同时为零，则 $X_1^2=0$，所以在任一点的剩余域中 $X_1=0$。此时三个射影坐标均为零，不存在这样的射影点。因此顶点坐标标准开图已经覆盖闭包。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

设两个不同极大锥的局部字符相等于 $m$。在 $kD$ 的两张图上局部字符仍相同，都是 $km$，且因原来全局生成，$kD$ 的截面也全局生成。在对应固定点，把基截面分别除以该局部生成元。指数不同于 $km$ 的基截面除后是具有非零半群指数的正则单项式，必在固定点消失；指数为 $km$ 的截面则为常数一而不消失。于是两个固定点在完整截面映射下始终都是同一个只有 $X_{km}$ 非零的射影点。对任意 $k>0$ 都如此，故没有正幂能给闭嵌入。ample 线丛存在某个 very ample 正幂，矛盾，所以 $D$ 不是 ample。

</div>

## 第四十九章题解

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

三条边界曲线各自自交为一，且每对不同曲线也交一次，所以对任意 $i$，
$$
 D\cdot D_i=\sum_j a_j (D_j\cdot D_i)
 =a_1+a_2+a_3=:d.
$$
因此所有边界交数相同且等于 $d$。由 nef 与 ample 判据，$D$ nef 当且仅当 $d\ge0$，ample 当且仅当 $d>0$。这也与类群中的 $[D]=dH$ 相符。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

对于 $F_3$，不同类型的边界曲线为 $F,S,S+3F$（有两条同类纤维 $F$）。$D=2S+7F$ 的交数依次为 $2,7-3\cdot2=1,7$，全部正，故 ample（也 very ample）、nef 且全局生成。$D'=2S+6F$ 的对应交数为 $2,6-6=0,6$，全部非负而有零项，故 nef、全局生成，但不 ample。制约严格正性的曲线是自交 $-3$ 的截面 $S$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

$D=aH-bE$ 对 $E,H-E,H$ 的交数分别为 $b,a-b,a$。
- $(a,b)=(4,1)$ 时为 $1,3,4$，全部严格正，故 ample 且 nef。
- $(3,3)$ 时为 $3,0,3$，全部非负，但曲线 $H-E$ 的交数为零，故 nef 而不 ample。
- $(2,-1)$ 时为 $-1,3,2$，例外曲线 $E$ 交数为负，故非 nef，也非 ample。
这恰与区域 $a>b>0$ 和 $a\ge b\ge0$ 的判别一致。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

第一极大锥 $\langle(1,0),(0,1)\rangle$ 的局部字符为 $m_1=(0,0)$；第二极大锥 $\langle(0,1),(-1,-1)\rangle$ 的局部字符为 $m_2=(d,0)$。共享射线是 $v_2=(0,1)$，其后一射线为 $v_3=(-1,-1)$，故满足 $\epsilon_2(v_2)=0,\epsilon_2(v_3)=-1$ 的格向量为 $\epsilon_2=(1,0)$。因此
$$
 m_2-m_1=(d,0)=d\,\epsilon_2.
$$
而曲面上三个射线除子类均为超平面类，其两两交数（包括自交）均为一，故给定除子 $D$ 与 $D_2$ 的交数为 $d$。于是差系数正好等于 $D\cdot D_2$。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

对 $-K=2S+(h+2)F$，与纤维、负截面和另一截面的交数为 $2,2-h,h+2$。由边界判据：
- $h=0$：三种交数均为二，nef 且 ample。
- $h=1$：交数为 $2,1,3$，nef 且 ample。
- $h=2$：交数为 $2,0,4$，nef 但不 ample。
- $h=3$：交数为 $2,-1,5$，非 nef 且不 ample。
ample 要求每一条边界曲线交数严格正，不能只依靠其他曲线交数很大作补偿。对于 $h\ge2$，负截面上的反典范交数 $2-h$ 恰好违反严格正性。

</div>

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**解。** 格映射乘 $-2$ 将非负射线送入非正射线，将非正射线送入非负射线，所以相容。设源环面坐标为 $t$，源零点图坐标为 $t$、无穷远图坐标为 $s=t^{-1}$；目标相应坐标为 $z,w=z^{-1}$。在环面上 $z=t^{-2}$。源零点图应映入目标无穷远图，拉回 $w=z^{-1}=t^2$，是正则多项式；源无穷远图映入目标零点图，拉回 $z=s^2$，也正则。在重叠环面上两表达互为反演，故粘合为全局态射。源点 $t=0$ 映至目标 $w=0$（无穷远点），源点 $s=0$ 映至目标 $z=0$（零点）。两边界点互换，且局部参数均取平方。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**解。** 第一象限 $\sigma$ 中 $\varphi(1,0)=1$、$\varphi(0,1)=-1$，其像是整个实直线。它不包含于 $\mathbb A^1$ 的非负射线，也不包含于 $\mathbb P^1$ 扇面的任何单独锥（两个射线及零锥）。故按 (50.2)，两种目标都无法延拓。环面坐标拉回是 $x/y$；在原点附近如果沿曲线 $(x,y)=(ct,t)$ 逼近，则函数在泛点恒为 $c$。对 $\mathbb A^1$ 或 $\mathbb P^1$，不同常值 $c$ 的态射极限彼此不同（例如取 $c=1$ 及另一个不同非零常数，若基域仅有两个元素，可先扩域）。同一原点却只应有一个像，故不能定义全局态射。这与扇面条件的障碍一致。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**解。** 因 $\varphi(a,b)=2a+3b$ 对 $a,b\ge0$ 非负，第一象限整锥都映入目标非负射线，所有面也相容。设目标坐标为 $t$，源坐标为 $x,y$，则对偶格映射将 $1$ 送到 $(2,3)$，故 $k[t]\to k[x,y]$ 给 $t\mapsto x^2y^3$。两条源射线各自都映到正射线，满锥的相对内部也映入正射线的相对内部，所以三者对应轨道均送到目标零点。实际上源横轴射线轨道满足 $x=0,y\ne0$，纵轴射线轨道满足 $y=0,x\ne0$，满锥轨道是 $(0,0)$；在这些点上 $x^2y^3$ 都为零。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**解。** 对第一象限的坐标 $x=\chi^{(1,0)},y=\chi^{(0,1)}$，一参数 $v=(2,3)$ 给 $(x,y)=(t^2,t^3)$，在 $t=0$ 处为 $(0,0)$，即满锥的指定点。取 $v=(0,3)$ 得 $(x,y)=(1,t^3)$，极限为 $(1,0)$。因为 $v$ 落在纵轴射线的相对内部而不是满锥内部，函数 $\chi^{(1,0)}$ 与 $v$ 的配对为零；该字符的极限仍是非零的一。此点正是纵轴射线对应轨道的指定点，而不是满锥的指定点。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**解。** 源目标环面均为 $\mathbb G_m^2$；矩阵对角元为二和一，故群同态为 $(x,y)\mapsto(x^2,y)$，核由 $x^2=1,y=1$ 定义，等于 $\mu_2\times\{1\}$。其坐标环为 $k[x,x^{-1}]/(x^2-1)$，作为 $k$ 向量空间基为 $1,x$，长度二。若特征不为二，扩到代数闭域后二次式分裂为两个不同根 $\pm1$，有两个几何点，均约化。特征二时 $x^2-1=(x-1)^2$，只有几何点 $x=1$，但局部环中 $x-1$ 非零且平方为零，因此仍为长度二的非约化群概形，而不是长度一的平凡核。

</div>

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**解。** 仿射直线的扇面由零锥和非负射线组成，支撑仅为 $[0,\infty)$，不完备，故其结构态射不适当。具体取 $R=k[[t]],K=k((t))$，$p\in\mathbb G_m(K)$ 的坐标为 $t^{-1}$，则赋值向量为 $-1$，不在该扇面支撑内；若能延拓为 $\mathbb A^1$ 上的 $R$ 点，则 $t^{-1}$ 必属于 $R$，矛盾。射影直线的扇面包含零锥、非负与非正射线，支撑为整个实直线，因而完备且适当。在该例中同一点可以延拓到无穷远图，其倒数坐标为 $t$，特殊点为零。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**解。** 商格为 $\mathbb Z^2/\mathbb Z(1,0)\cong\mathbb Z$，用第二坐标表示商投影。包含 $\sigma$ 的锥是 $\sigma$ 自身以及相邻的两个满锥，即分别由 $(1,0),(0,1)$ 和 $(-1,-1),(1,0)$ 生成的锥。其像依次是零锥、非负射线、非正射线。故商扇面恰为射影直线标准扇面。根据 (51.3)，$V(\sigma)\cong\mathbb P^1$，它是射影平面中对应原射线的不变边界直线。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**解。** 源扇面是 $\mathbb P^1$ 的一维完备扇面与 $\mathbb A^1$ 的非负射线扇面的乘积，格投影 $\varphi(a,b)=b$ 对每个乘积锥均映入非负射线或零锥，故相容，且为满格同态。映到零锥的源锥恰是乘积扇面第一因子的各锥与第二因子零锥的乘积；核格为第一坐标 $\mathbb Z$，对应核扇面就是射影直线扇面。因此由 (51.6)，$f^{-1}(\mathbb G_m)\cong\mathbb P^1\times\mathbb G_m$，所有目标环面上的纤维为 $\mathbb P^1$（在目标点的剩余域上理解）。整个源簇的乘积仿射图坐标环本来就是两个因子图的张量积，格投影态射即第二坐标的结构投影；零点的概形纤维同样为 $\mathbb P^1$，没有额外厚度。这个例子没有边界纤维跳变，与平面吹起形成对照。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**解。** 乘三保持两相反射线的符号，故相容，给射影直线上的态射 $z\mapsto z^3$。目标 $1$ 位于稠密环面，两个边界点都映到相应边界点，所以该纤维全在源环面内，坐标环为
$$
 k[z,z^{-1}]/(z^3-1).
$$
其长度为三。若基域特征不为三，导数 $3z^2$ 在所有根处非零，扩到代数闭域后为三个不同约化点；若特征三，则 $z^3-1=(z-1)^3$，唯一几何点是 $z=1$，局部环有非零幂零元 $z-1$，长度仍三。此格同态不是满格同态，所以不能以 (51.6) 的零核格误判纤维为单个约化点。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**解。** 第一图坐标为 $(u,y)$，态射为 $(x,y)=(uy,y)$；目标点 $(0,y_0)$ 的纤维理想是 $(uy,y-y_0)$。因 $y_0\ne0$，商环为 $k[u]/(u)\cong k$，即唯一约化点 $(u,y)=(0,y_0)$。它不能出现在第二图：那里映射为 $(x,v)\mapsto(x,xv)$，若 $x=0$ 则 $y=xv=0$，不可能是 $y_0$。在目标原点上，第一图纤维理想为 $(uy,y)=(y)$，第二图为 $(x,xv)=(x)$；两图交集处 $u,v$ 互逆，限制到纤维后仍有 $uv=1$。故两份仿射直线 $\operatorname{Spec}k[u]$ 与 $\operatorname{Spec}k[v]$ 按反演粘合，恰为约化的 $\mathbb P^1$。

</div>

## 第五十二章习题解答

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

写 $u=\chi^1$，则 $A=k[u^3]\subseteq B=k[u]$。令 $t=u^3$，$B$ 的每个单项式唯一写成 $t^a u^r$，$a\ge0,0\le r<3$。故 $1,u,u^2$ 是 $A$-模基，而局部化到 $k(t)$ 后仍为三维整代数，必为域 $k(u)$。所以函数域次数为 $3$，即使特征为三亦然。目标零点由 $(t)$ 定义，其方案纤维的坐标环为
$$
 B/(t) B=k[u]/(u^3).
$$
它只有一个几何点，长度三。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

设 $x=\chi^{(1,0)},y=\chi^{(0,1)}$。偶次总次数的非负指数单项式由 $x^2,xy,y^2$ 生成：若两指数都偶就单独除二；若都奇则先去掉一个 $xy$。因此 $A=k[x^2,xy,y^2]$，可写为
$$
 A\cong k[u,v,w]/(uw-v^2),\quad B=k[x,y].
$$
该表示的单射性来自任意多项式模 $uw-v^2$ 可化为 $v$ 次数至多一的 $k[u,w]$ 线性组合，映到不同指数的 $x,y$ 单项式，故无额外关系。任意总次数奇的单项式至少含 $x$ 或 $y$，去除其一即偶次；偶次单项式已经在 $A$ 中。所以 $1,x,y$ 作为 $A$-模生成 $B$。不过 $x^2y=(xy)x$ 之类给出关系，例如 $y^2x=(xy)y$，这三个元素不是自由基。元素 $x,y$ 各满足首一二次方程，且 $k[x,y]$ 在 $k(x,y)$ 中正规，因此 $A$ 在该函数域中的整闭包就是 $B$。这里正规化在一个更大的函数域中，而不是断言 $A$ 本身不正规。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

整数矩阵行列式为 $6$，故格指数为 $6$。所有矩阵元素最大公约数为一，因此第一 Smith 因子为一；第二由乘积为六确定为六。这也可由行列初等运算显式实现：先交换两列得到第一项 $1$，此时矩阵为 $\begin{pmatrix}1&2\\3&0\end{pmatrix}$；第二行减三倍第一行，再第二列减二倍第一列，最后第二行乘 $-1$，得到 $\operatorname{diag}(1,6)$。故核为 $\mu_6$（另一个因子 $\mu_1$ 平凡），长度六。特征二有 $t^6-1=(t^3-1)^2$、三点各长二；特征三有 $t^6-1=(t^2-1)^3$、两点各长三。两种情形的总长度仍为六。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

$\operatorname{diag}(2,3)$ 实线性延拓将每个坐标象限及其面保持不变，因此原四象限扇面正好等于目标扇面的全部逆像。由 (52.5) 态射有限，次数为指数 $6$。在第一象限仿射图上其坐标环映射为 $k[t,s]\to k[x,y]$、$t\mapsto x^2,s\mapsto y^3$；其他象限使用对应逆坐标，也分别是二、三次乘方。若源新增 $(1,1)$ 射线，两个新满锥严格细分第一象限，扇面相容性仍成立，却不再等于目标扇面的逆像，故对应态射不有限。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

新增射线 $\rho=\mathbb R_{\ge0}(2,1)$ 位于目标第一象限的相对内部，故其对应轨道映向目标满锥的零维轨道，即原点。在商格 $\mathbb Z^2/\mathbb Z(2,1)\cong\mathbb Z$ 中，可用 $(a,b)\mapsto a-2b$ 给出同构，原第一象限两条边界射线分别映成正、负方向。含 $\rho$ 的两个满源锥投影成相反两条射线，故商扇面就是 $\mathbb P^1$ 扇面。由 (51.3)，$V(\rho)\cong\mathbb P^1$。它的全部轨道（包括相邻满锥的零维轨道）映到目标原点，故该纤维包含一条完整曲线。有限态射的任一域值纤维为有限维代数的谱，维数为零，所以此态射不有限。这也与 (52.5) 的细分判据一致。

</div>

## 第五十三章习题解答

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

原始射线分别为 $1,-1$，格乘 $d$ 把每个原始向量送到目标原始向量的 $d$ 倍。因此 $e_0=e_\infty=d$。若特征不除 $d$，则 $R=(d-1)([0]+[\infty])$。取 $K_Y=-[0]-[\infty]$，其拉回为 $-d([0]+[\infty])$，加 $R$ 等于 $-[0]-[\infty]=K_X$。若特征整除 $d$，则 $\mathrm d(t^d)=d\,t^{d-1}\mathrm dt=0$，所以目标非零最高次微分的拉回可为零，不能用它的零点阶定义 (53.9) 中的温和分歧除子。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

对第一条目标射线，解 $(2a+b,3b)=(r,0)$ 得 $b=0$，源原始向量 $(1,0)$ 映至 $(2,0)$，故 $e=2$。对第二条目标射线，解 $2a+b=0$ 且 $3b>0$，最小原始向量 $(-1,2)$ 映至 $(0,6)$，故 $e=6$。格指数为 $|\det\varphi|=6$，由 (53.4) 剩余函数域次数分别是 $6/2=3$ 与 $6/6=1$。这也可以用商格验证：第一条用第二坐标表示，映为乘三；第二条源商格由 $(a,b)\mapsto2a+b$ 表示，目标商格由第一坐标表示，映为恒等。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

适配矩阵为 $\begin{pmatrix}4&0&0\\2&3&1\\-1&0&2\end{pmatrix}$，指数 $4\cdot3\cdot2=24$，边界指数为四，剩余次数六。目标边界定义方程 $t=0$ 的拉回给 $x^4w_1^2w_2^{-1}=0$；因 $w_1,w_2$ 为单位，等价于理想 $(x^4)$。有
$$
 f^*(dz_1/z_1)=3\,dw_1/w_1,\qquad
 f^*(dz_2/z_2)=dw_1/w_1+2\,dw_2/w_2.
$$
其外积为 $6\,dw_1/w_1\wedge dw_2/w_2$。$dt$ 的拉回与之外积时只有 $4x^3w_1^2w_2^{-1}dx$ 贡献，故
$$
 f^*\eta_Y/\eta_X=24x^3w_1^2w_2^{-1}.
$$
在特征零下其沿边界的零点阶为三，等于 $e-1$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

二维格上矩阵为 $\operatorname{diag}(q,q)$，次数为 $q^2$。三条射线的各自原始向量均映到自己 $q$ 倍，故各 $e=q$。设三条环面边界为 $D_1,D_2,D_3$，每条都是一条射影直线，类为 $H$。因此
$$
 R=(q-1)(D_1+D_2+D_3)\sim3(q-1)H.
$$
由 (53.5) 得 $f^*H\sim qH$，故 $f^*K_Y+R\sim-3qH+3(q-1)H=-3H=K_X$。注意总次数平方与每条边界分歧指数不同。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

格矩阵为 $\operatorname{diag}(p,1)$，次数 $p$。边界 $x=0$ 的原始向量 $(1,0)$ 映为 $(p,0)$，故分歧指数 $p$，剩余域映射 $k(y)\to k(y)$ 为恒等，次数一。边界 $y=0$ 的原始向量 $(0,1)$ 映为 $(0,1)$，故分歧指数一；剩余域扩张为 $k(x^p)\subset k(x)$，次数 $p$ 且纯不可分。若目标坐标为 $t,s$，则
$$
 f^*(dt\wedge ds)=d(x^p)\wedge dy=0.
$$
虽然两个边界的离散赋值指数都仍正常定义，但拉回微分没有非零的行列式，不能从其零极点阶导出温和分歧公式。这说明即使某条边界指数为一，也不能省略关于整体可分性与剩余域扩张的条件。

</div>

## 第五十四章习题解答

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

升高向量 $(0,1),(e_i,1)$ 给出 $\widetilde M$ 的一组格基，所以闭基本平行体采用 $[0,1)$ 时唯有原点是格点。故 $h_P^*(z)=1$，由 (54.6) 得 $L_P(n)=\binom{n+r}{r}$。也可以直接验证：格点为 $m_i\ge0$ 且 $\sum_{i=1}^r m_i\le n$ 的整数数组，令 $m_0=n-\sum_i m_i$，得到 $r+1$ 个非负整数的弱合成，总数为 $\binom{n+r}{r}$。其体积为 $1/r!$，与首项系数一致。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

各坐标可独立选取整数 $0,\ldots,an$、$0,\ldots,bn$，故
$$
 L_P(n)=(an+1)(bn+1)=abn^2+(a+b)n+1.
$$
用 (54.6) 在 $n=0,1,2$ 代入，得到 $h_0^*=1$、
$h_1^*=(a+1)(b+1)-3=ab+a+b-2$，以及
$$
 h_2^*=(2a+1)(2b+1)-3(a+1)(b+1)+3
       =ab-a-b+1.
$$
因此 $h_P^*=1+(ab+a+b-2)z+(a-1)(b-1)z^2$。系数和 $1+ab+a+b-2+ab-a-b+1=2ab$，是面积 $ab$ 的两倍，符合 (54.7)。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

膨胀后二坐标非负且和至多 $2n$。用松弛变量凑成三项和 $2n$，得
$$
 L_P(n)=\binom{2n+2}{2}=2n^2+3n+1.
$$
因此 $h_0^*=1,h_1^*=L_P(1)-3=3,h_2^*=L_P(2)-3L_P(1)+3=15-18+3=0$。所以 $h_P^*=1+3z$。格单位正方形面积为一时此三角形面积为二，且归一化的格三角剖分体积 $2!\operatorname{vol}=4$；正好是分子系数和。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

两个闭三角形都是格基单纯形：顶点差矩阵行列式绝对值一。因此各自的升高锥格点生成函数为 $(1-z)^{-3}$。交集为升高对角线的二维锥，其高度 $n$ 的格点是 $(j,j,n)$、$0\le j\le n$，共 $n+1$ 个，生成函数为 $(1-z)^{-2}$。若直接相加，会把恰在交集的格点重复计数一次。包含排除得
$$
 \sum_{n\ge0}L_P(n)z^n=\frac{2}{(1-z)^3}
                         -\frac{1}{(1-z)^2}
                         =\frac{1+z}{(1-z)^3}.
$$
故 $h_P^*(z)=1+z$，对应 $L_P(n)=(n+1)^2$。半开锥分解通过仅向一侧分配公共面的方式实现相同计数，不需额外的减法。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

$h_P^*(z)=1+4z^2$，于是
$$
 L_P(1)=\binom43+4\binom23=4,\quad
 L_P(2)=\binom53+4\binom33=14,\quad
 L_P(3)=\binom63+4\binom43=36.
$$
四个一次格点作允许重复的无序二重选择至多产生 $\binom{4+1}{2}=10$ 个和。$2P$ 含十四个格点，所以至少有四个不能由两个一次格点相加得到。在这个四面体中四个顶点仿射独立，两个不同无序二重选择的和不可能相同，否则产生系数和为零的非平凡仿射关系。因此恰有十个不同的和，恰有四个额外格点。

</div>

## 第五十五章习题解答

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

内部格点满足各 $m_i\ge1$ 且 $\sum_i m_i\le n-1$。引入 $m_0=n-\sum_i m_i\ge1$，即为 $r+1$ 个正整数之和为 $n$。若 $n\ge r+1$，其数为 $\binom{n-1}{r}$，若 $1\le n<r+1$ 则为零，与二项式多项式值一致。由 $L_P(n)=\binom{n+r}{r}$，
$$
 (-1)^r L_P(-n)=(-1)^r\binom{-n+r}{r}=\binom{n-1}{r}.
$$
与直接计数吻合。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

$L_P(n)=(2n+1)^2$。代入所得 $h_0^*=1,h_1^*=9-3=6,h_2^*=25-27+3=1$，所以 $h_P^*(z)=1+6z+z^2$。内部格点满足 $-n+1\le x,y\le n-1$，正是 $(n-1)P\cap M$。原始内法向为 $\pm e_1,\pm e_2$ 且面距均为一，故极多面体为 $\operatorname{conv}(\pm e_1,\pm e_2)$（在对偶格中理解这些单位向量），亦即 $|u|+|v|\le1$ 的菱形。其顶点全是格点，证明 $P$ 反身。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

$L_P(n)=3n+1$；在一维，$h^*=1+(L_P(1)-2)z=1+2z$。由条件 $m v\ge-1$ 对 $m=-1,2$ 均成立，得 $v\le1$ 与 $v\ge-1/2$，故 $P^\circ=[-1/2,1]$，不是格多面体。内部膨胀格点为 $-n+1,\ldots,2n-1$，个数 $3n-1=-L_P(-n)$。而 $(n-1)P$ 的格点数是 $3(n-1)+1=3n-2$，少一个。回文式右侧 $z h_P^*(1/z)=z+2$，不等于 $1+2z$，与不反身一致。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

截面多面体是 $(0,0),(d,0),(0,d)$ 三角形。在 $n$ 倍膨胀三角形内部，$x,y\ge1$ 且 $x+y\le nd-1$。令 $x'=x-1,y'=y-1$，则 $x',y'\ge0$、$x'+y'\le nd-3$。若 $nd<3$，无解；若 $nd\ge3$，个数为
$$
 \binom{nd-1}{2}.
$$
另一方面 $\mathbb P^2$ 的 $K=-3H$，故 $\mathcal O(nD+K)=\mathcal O(nd-3)$。当 $nd<3$ 为负次数，无非零全局截面；当 $nd\ge3$，全局截面为三变量的 $nd-3$ 次齐次多项式，维数 $\binom{nd-1}{2}$。两条路径得到相同答案，也覆盖 $nd=1,2$ 的零情形。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

四条不等式可写为 $\pm x\pm y\ge-1$，全部四种符号的原始法向为 $(\pm1,\pm1)$。故极多面体为 $[-1,1]^2$，反身性成立。按 $j=|x|+|y|$ 分层，$j=0$ 时有一点；$j>0$ 时沿四条轴有四点，非轴点有 $4(j-1)$ 个，所以总计 $4j$ 个。于是
$$
 L_P(n)=1+\sum_{j=1}^n4j=2n^2+2n+1.
$$
由 $h_0^*=1,h_1^*=5-3=2,h_2^*=13-15+3=1$ 得 $h^*=1+2z+z^2$，关于维数二回文。内点满足 $|x|+|y|\le n-1$，其数为 $L_P(n-1)=2n^2-2n+1=L_P(-n)$，符合互反公式。

</div>

## 第五十六章习题解答

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

以 $X_0\ne0$ 为仿射图，$x=X_1/X_0,y=X_2/X_0$。次数 $d$ 齐次截面 $X_0^{d-i-j}X_1^iX_2^j$ 除以 $X_0^d$ 后是 $x^iy^j$，其中 $i,j\ge0,i+j\le d$。模 $(x,y)^{k+1}$ 后仅余 $i+j\le\min(k,d)$ 的单项式，并且它们线性无关。故秩为 $\binom{\min(k,d)+2}{2}$。目标维数为 $\binom{k+2}{2}$，所以满射恰当且仅当 $k\le d$，与顶点两条格边均长 $d$ 的判据一致。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

左下角坐标为 $(i,j)$，局部射流基要求 $i,j\ge0,i+j\le k$；对应全局字符还要求 $i\le a,j\le b$。因此秩为
$$
 \sum_{i=0}^{\min(a,k)}\bigl(1+\min(b,k-i)\bigr).
$$
在 $a=2,b=4,k=3$ 时，各项为 $4,3,2$，和为九；目标维数 $\binom52=10$。唯一缺失的目标单项式为 $x^3$，因为第一条边只有格长二，而第二条格长四仍允许三次沿纵向射流。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

左下角域为 $i,j\ge0,i+j\le2$，右下角域为 $4-i,j\ge0,(4-i)+j\le2$。二者均包含于矩形，各有六点。公共条件相加得 $4+2j\le4$，故 $j=0$，两个不等式同时迫使 $i=2$。交集恰为 $(2,0)$。由 (56.6)，秩 $6+6-1=11$，目标维数十二，亏损一；正是此公共字符的系数无法独立指定两次。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

三点的总要求为 $(1+1)+(0+1)+(0+1)=4$，而所有边格长度 $L_{\min}=3$，所以用 56.5 的 $k=3$ 定理得满射。也可直接检查角域：一阶顶点角域是该顶点及其两个相邻原始格步点，由于边长三，这两个格步点均不是任何其他顶点；两个零阶角域仅各含对应顶点，三集合两两不交且均包含于正方形。故目标维数 $3+1+1=5$，联合映射秩五。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

多面体为 $[0,d]$ 的整数区间，两个角域分别为 $\{0,\ldots,a\}$ 与 $\{d-b,\ldots,d\}$。由 (56.7) 满射当且仅当 $a,b\le d$ 且 $a<d-b$，即 $a+b<d$（该式本身已保证各自小于 $d$）。若 $a+b<d$，两个截断角域并集大小 $a+b+2$；否则两端截断区间相交或已经覆盖整区间，秩为 $d+1$。边界情形 $a+b=d-1$ 恰有 $a+b+2=d+1$。因而统一可写秩为 $\min(a+b+2,d+1)$，包含 $a$ 或 $b$ 超过 $d$ 的情形。

</div>

## 第五十七章习题解答

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

截面多面体为格边长四的三角形，原截面维数 $\binom62=15$，所吹起顶点的最短边长 $\ell_v=4$。用 (57.8)，$m=0,1,3,4,5$ 的截面数分别为
$$
 15,\quad 15-\binom22=14,\quad
 15-\binom42=9,\quad
 15-\binom52=5,\quad
 15-\binom62=0.
$$
全局生成范围是 $0\le m\le4$，故前四个全局生成，$m=5$ 不全局生成。ample 范围为 $0<m<4$，例中 $m=1,3$ ample；$m=0$ 的例外曲线次数零，$m=4$ 时最短边严格变换次数零，$m=5$ 时次数负一。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

截角约束为 $x+y\ge2$，故多面体顶点为 $(2,0),(2,5),(0,5),(0,2)$。原矩形含 $3\cdot6=18$ 个格点，被删掉的是 $(0,0),(1,0),(0,1)$，故余十五点；这也等于 $18-\binom32$。最短边格长二，$m=2$ 达到端点，因而全局生成而非 ample，原水平边严格变换上次数为 $2-2=0$，直接说明非 ample。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

第一张图的坐标为 $x_1,z_2=x_2/x_1,z_3=x_3/x_1$，故单项式拉回为
$$
 x_1^2(x_1z_2)^3(x_1z_3)=x_1^6 z_2^3 z_3.
$$
因 $E$ 在该图由 $x_1=0$ 定义，而剩余因子在 $E$ 的泛点为单位，消失阶为六，等于原总次数。对应字符格基为 $u_1,u_2-u_1,u_3-u_1$，对偶原始向量为 $n_1+n_2+n_3,n_2,n_3$，故这一新图的格锥由这三向量的非负实组合生成。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

例外除子 $E\cong\mathbb P^2$，$\pi^*\mathcal O(3)|_E$ 平凡且 $\mathcal O(-2E)|_E=\mathcal O_E(2)$，故新线丛在 $E$ 的限制为 $\mathcal O_E(2)$。原三条相邻格边均长三，其严格变换上的次数均为 $3-2=1$。原截面维数为 $\binom63=20$，删去角域中总次数小于二的非负三元组，共 $\binom43=4$，故剩十六维。因为 $0<2<3$，(57.7) 保证严格支撑，故新线丛 ample，确实给出嵌入。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

原矩形格点为 $i=0,1$ 和 $j=0,1,2,3$ 的所有组合，共八点。要求 $i+j\ge3$，留下 $(0,3),(1,2),(1,3)$ 三点，所以截面维数三。由于最短格边长一，$m=3>\ell_v+1=2$，二项式公式超出适用范围；盲用会给 $8-\binom42=2$，比正确值少一，因为角域中 $(2,0)$ 本来不在原矩形却被误扣一次。且 $m>\ell_v$，由 (57.6) 新线丛不全局生成，最短边严格变换上次数 $1-3=-2$。这说明有非零截面与全局生成是不同性质。

</div>

## 第五十八章习题解答

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

射线 $1$ 对应 $0$、射线 $-1$ 对应 $\infty$。自然等变线丛的两条过滤分别在 $-a$ 与 $-b$ 跳跃：低于阈值为零，不低于阈值为 $k$。因此字符 $x^j$ 在两图同时延拓当且仅当 $j\ge-a$ 且 $-j\ge-b$，也就是 $-a\le j\le b$。这些字符独立且张成全部截面，维数为 $\max(a+b+1,0)$，与 $\mathbb P^1$ 上次数 $a+b$ 的线丛截面数一致。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

对第一射线，基 $e_1,e_2$ 的阈值为 $-1,2$，故过滤在 $j<-1$ 为零、$-1\le j<2$ 为 $ke_1$、$j\ge2$ 为 $E$；第二射线的阈值为 $2,-2$，故在 $j<-2$ 为零、$-2\le j<2$ 为 $ke_2$、$j\ge2$ 为 $E$。次数 $(0,0)$ 的权条件给 $ke_1\cap ke_2=0$；次数 $(0,3)$ 给 $ke_1\cap E=ke_1$；次数 $(2,-1)$ 给 $E\cap ke_2=ke_2$。也可直接由齐次自由基判定：相减后的各坐标非负恰好给出同一结果。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

一维纤维为 $N\otimes k\cong k$，两条原始射线向量都生成同一整条纤维。两过滤均在 $-1$ 跳跃。设 $x$ 是第一图坐标，$y=x^{-1}$ 为第二图坐标，则两局部基为 $\partial_x$ 与 $\partial_y$。在重叠图上由 $\partial_y(x)= -y^{-2}=-x^2$ 得 $\partial_y=-x^2\partial_x$。过渡乘子为 $x^2$ 乘非零常数，故线丛次数二，即 $\mathcal O(2)$。也可由两个边界除子系数均为一得到相同结论，且在特征二时常数 $-1$ 仍为单位。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

在 $A=k[x,x^{-1}]$ 上令 $Q=A$，采用 $\deg x=1,\deg x^{-1}=-1$。它是由单位元素生成的自由分次模，且 $x$ 是单位，所以 $xQ=Q$，从而 $Q/xQ=0$ 却有 $Q\ne0$。这里非零次数遍历所有整数，没有最小值。正文使用 $A=k[x_1,\ldots,x_r]$ 及所有变量正总次数，有限齐次生成元的最小总次数给所有非零项提供统一下界，因此可作最小次数矛盾证明。Laurent 环不具备这一前提；此外 $(x)$ 在 Laurent 环中不是真极大理想，不能当作固定点纤维。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

对偶基的阈值为原阈值的相反数，故排序后为 $-3,-1$。张量积基由四种组合给出，阈值分别为
$$
 1-2=-1,\qquad 1+5=6,\qquad
 3-2=1,\qquad 3+5=8.
$$
排序为 $-1,1,6,8$。在 $j=1$ 时恰前两个跳跃已经发生，故过滤维数为二。原第一个丛的过滤在 $j=1$ 非零且只有一个基方向；其对偶过滤不是把这个同一子空间原样搬过来，而要取负指数和相应的消灭子空间，见 (58.7)。

</div>

## 第五十九章习题解答

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

取 $E=L\oplus L'$，任一非零向量分别构成两线的基。全部过滤都按此直和分裂，故公式 (59.2) 的仿射图模也按这两个分量分裂，粘合保持分解。第一条线 $L$ 在前两条射线跳跃于 $-1$、第三条跳跃于零；第二条线 $L'$ 则前两条跳跃于零、第三条跳跃于 $-1$。按 (58.5) 转成边界除子，系数分别为 $(1,1,0)$ 和 $(0,0,1)$。射影平面每个环面边界直线类都等价于 $H$，故普通线丛分别为 $\mathcal O(2)$ 与 $\mathcal O(1)$。这个分解还保留了所指定的自然等变结构。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

若存在等变向量丛，58.2 给该极大仿射锥的一组两元素齐次自由基。由 (58.4)，三条射线的中间一维过滤子空间都必须是此组纤维基的坐标直线之一。但只有两个坐标直线，而指定的三条互不相同，违反必要条件 (59.1)。所以不存在所要求的等变向量丛，第四条射线不论怎样指定都不能修复这一个极大锥上的矛盾。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

对 $m=(a,b)$，三个配对为 $(a,b,-a-b)$。切丛三个中间过滤为不同直线，所以只可能全三配对为零，或为 $(-1,0,1)$ 的排列，理由是配对整数、和为零、不能低于 $-1$ 或同时两个为 $-1$。于是权 $(0,0)$ 的维数为二，其余非零权分别为
$$
 (-1,0),\ (-1,1),\ (0,-1),\ (0,1),\ (1,-1),\ (1,0),
$$
每个权的维数为一（由配对等于 $-1$ 的射线直线张成）。总维数八，其他权均为零。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

在纤维中选基 $e_1=n_1,e_2=n_2$。保留前两条中间直线 $ke_1,ke_2$ 要求线性映射是对角矩阵 $\operatorname{diag}(\lambda,\mu)$（允许某些对角项为零）。第三条中间直线为 $k(e_1+e_2)$；它被保留当且仅当 $(\lambda,\mu)$ 是 $(1,1)$ 的倍数，即 $\lambda=\mu$。所以过滤自同态空间是标量矩阵代数 $k$，由 (59.6) 正好是等变自同态代数；其中非零元素给等变自同构。这并没有通过过滤分类计算所有非等变自同态。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

两个单位元纤维均为 $k$，等变态射在稠密环面平凡化中由一个标量决定。若标量非零，则沿每条射线必须在源过滤刚跳跃处 $j=-d_\rho$ 已经属于目标过滤，目标阈值为 $-c_\rho$，故条件为 $-d_\rho\ge-c_\rho$，即 $c_\rho\ge d_\rho$ 对所有 $\rho$。反之若全部满足，恒等线性映射保持过滤，由 (59.6) 延拓。故等变态射空间维数为一若逐射线系数不等式成立，否则零。另一方面所有普通丛态射由 $H^0(\mathcal O(C-D))$ 给出；自然环面作用下的权零截面是常字符 $\chi^0$ 的倍数，它延拓恰好当 $0\ge-(c_\rho-d_\rho)$ 对每条射线成立。也就是说过滤判据正好选出普通态射的等变（权零）部分。

</div>

## 第六十章习题解答

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

若 $L=L'$，两非零补空间分别位于 $(0,1),(2,4)$，各维数一；其余 $w_{ij}=0$。线丛次数 $-1,-6$，故 $h^0=0,h^1=0+5=5$，Euler 示性数为 $-5$。若 $L\ne L'$，非零 $w$ 位于 $(0,4),(2,1)$，均为一，线丛次数 $-4,-3$。这时 $h^0=0,h^1=3+2=5$，Euler 示性数仍为 $-5$。两种分解的次数总和均为 $-7$，秩为二，故 $\chi=2-7=-5$。尽管普通线丛分解不同，在这个特定例子中两总上同调维数恰好相同；不能用这两个总维数反推出阈值配对。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

三个共同阈值对为 $(-2,0),(0,1),(2,-1)$，分解次数分别为 $2,-1,-1$。因此 $\mathcal E\cong\mathcal O(2)\oplus\mathcal O(-1)^{\oplus2}$ 作为普通向量丛。第一分量 $H^0$ 在 $m=-2,-1,0$ 各维一，$H^1=0$；后两分量的 $H^0,H^1$ 都为零，因为其阈值之和均为一。总维数 $h^0=3,h^1=0$，Euler 示性数三；秩三、次数总和零，也给三。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

切丛两阈值都是 $-1$，而 $\mathcal O(-3[0])$ 的正、负阈值分别为 $3,0$。张量后得 $i=2,j=-1$，次数 $-2-(-1)=-1$。$H^0$ 非零权需 $2\le m\le1$，没有整数满足。$H^1$ 非零权需 $1<m<2$，同样没有整数。故两者为零，这与普通线丛 $\mathcal O(-1)$ 的上同调吻合。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

取公共基 $e_1,e_1+e_2,e_3$。在正过滤中的阈值分别为 $0,1,2$；在负过滤中，$e_1$ 首次出现于二（它不在 $\langle e_1+e_2,e_3\rangle$ 中），$e_1+e_2$ 首次出现于零，$e_3$ 首次出现于一。故三个配对为 $(0,2),(1,0),(2,1)$。公共基的三个向量分别给出这三个 $w_{ij}=1$，其余为零，也可代入交空间公式 (60.3) 核对。线丛普通分解为 $\mathcal O(-2)\oplus\mathcal O(-1)\oplus\mathcal O(-3)$。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

$H^0$ 非零需 $3\le m\le1$，无权满足。$H^1$ 非零需 $1<m<3$，唯一整数权 $m=2$，该处维数一。普通线丛次数 $-i-j=-3+1=-2$，通常的 $\mathcal O(-2)$ 有 $h^0=0,h^1=1$，与这里的逐权结果一致。这个等变结构还额外确定了唯一非零的上同调权为二。

</div>

## 第六十一章习题解答

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

三线互异时交为零，和为 $E$，故 $h^0=h^2=0$。由 (61.6)，$V_1+V_2=E$，分子 $V_3$，分母为零，故 $h^1=1$。若恰两线同，例如 $V_1=V_2\ne V_3$，三者交为零、和为 $E$，且分子 $V_1\cap V_3=0$，故三个上同调均零。若相同的是其他两线，置换指标不改变维数。若三线全部相同为 $L$，则三交为 $L$、和为 $L$，故 $h^0=1,h^2=1$，而 (61.6) 分子分母同为 $L$，故 $h^1=0$。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

若 $V_1=E$，则三交为 $V_2\cap V_3$、三和为 $E$，故 $H^0_m=V_2\cap V_3$ 且 $H^2_m=0$。分配律商的分子为 $(E+V_2)\cap V_3=V_3$，分母为 $(E\cap V_3)+(V_2\cap V_3)=V_3$，故 $H^1_m=0$。若是 $V_2=E$ 同理；若 $V_3=E$，其分子和分母均为 $V_1+V_2$，也为零商，而端点公式照旧。这一消没并不要求另外两空间同时分裂。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

三射线的阈值为 $(2,1,1)$。令权 $m=(a,b)$，第三配对为 $c=-a-b$。由于 $a+b+c=0<2+1+1$，不可能三配对都达到阈值，所以 $H^0_m=0$。每个过滤是零或整个一维纤维，故由 61.3，$H^1_m=0$。$H^2_m$ 非零恰当且仅当三配对都低于阈值，即
$$
 a\le1,\qquad b\le0,\qquad c\le0,\qquad a+b+c=0.
$$
这迫使 $a\ge0$，故 $a=0$ 时 $b=c=0$；$a=1$ 时 $(b,c)=(-1,0)$ 或 $(0,-1)$。非零权为 $(0,0),(1,-1),(1,0)$，各维一。总维数 $h^0=h^1=0,h^2=3$，吻合 $\mathcal O(-4)$ 的线丛上同调。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

在权零时 $V_1=ke_1,V_2=ke_2,V_3=k(e_1+e_2)$，各两两交为零，故 $C^0=0,C^1=k^3,C^2=k^2$。以这三个生成元作一次项基、$e_1,e_2$ 作二次项基，则 $d^1$ 的矩阵为
$$
 \begin{pmatrix}1&0&1\\0&1&1\end{pmatrix}.
$$
它在任意特征中秩二，核为 $k(-1,-1,1)$，没有一次边界，故 $H^1_0\cong k$。在权 $(1,-1)$，三个配对为 $1,-1,0$，故 $V_1=E,V_2=0,V_3=k(e_1+e_2)$。$C^0$ 仅第二分量 $V_3\cap V_1$ 非零，维一；$C^1$ 维三、$C^2$ 维二。$d^0$ 在第二项 $c$ 上给 $(-c,0,c)$，单射；$d^1$ 因第一分量为 $E$ 而满射，其一维核正好为 $d^0$ 的像。故三次上同调皆零。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

第一配置中两两交分别为 $ke_1,ke_2,ke_3$，三交为零，三和为 $E$。所以 $h^0=h^2=0$；分配律商的分子是 $V_3$，分母为 $ke_2+ke_3=V_3$，故 $h^1=0$。第二配置中三平面都含 $ke_1$，互不相同，故它们的两两交及三交全为 $ke_1$，三和仍为 $E$。于是 $h^0=1,h^2=0$，分配律商的分子为新 $V_3$，分母为 $ke_1$，故 $h^1=1$。各单空间维数同为二，但相互位置与交空间不同，造成上同调差异。

</div>

## 第六十二章习题解答

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

射线矩阵 $\begin{pmatrix}1&2\\0&5\end{pmatrix}$ 行列式为五，格指数五。由 (62.8) 条件为 $v-2u\equiv0\pmod5$，对角群 $\mu_5$ 作用的 $x,y$ 权分别为 $-2,1$。逐个检查 $0\le u\le5$、$0\le v\le5-u$：当 $u=0$ 时 $v=0,5$；$u=1$ 时 $v=2$；$u=2$ 时 $v=4$ 超出范围；$u=3$ 时 $v=1$；$u=4$ 时所需 $v=3$ 超范围；$u=5$ 时 $v=0$。去掉常数后得到 $y^5,xy^2,x^3y,x^5$ 四个单项式。这个结论基于模五权条件，因而在特征五也对群概形不变量成立。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

有 $A=k[x^3,xy,y^3]=k[U,V,W]/(UW-V^3)$。在原点，关系 $UW-V^3$ 没有一次项，故极大理想模平方的余切空间由 $U,V,W$ 三个独立类张成，切空间维数三，而簇的维数二，原点不光滑。由 (62.7)，每条单射线原始向量生成饱和格，其指数一；零锥对应环面也光滑。二维锥除了这些轨道仅有原点，故所有其余几何点光滑。这种论证不需要对三次方在正特征中求可逆导数。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

满锥矩阵为 $\begin{pmatrix}1&1&0\\0&2&0\\0&0&1\end{pmatrix}$，行列式为二。前两射线都在平面 $z=0$，生成的格在该面的饱和格 $\mathbb Z^2\times0$ 中指数二；第一与第三射线为标准格向量，指数一；第二与第三射线可同 $(0,1,0)$ 扩充为格基（行列式绝对值一），指数也一。因此前两射线生成的二维面对应的一维轨道奇异，满锥指定点亦奇异，其余轨道光滑。分解格为 $\mathbb Z^2\oplus\mathbb Z$ 可见
$$
 X_{\sigma}\cong \operatorname{Spec}k[U,V,W]/(UW-V^2)\times\mathbb A^1.
$$
奇异轨道是一条 $\mathbb G_m$，闭包连同原点为 $\mathbb A^1$，正对应曲面奇点乘整条直线。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

令 $k[\mu_2]=k[t]/(t^2-1)=k[t]/((t-1)^2)$。余作用为 $x\mapsto x\otimes t$，于是偶次项 $x^{2n}$ 映到 $x^{2n}\otimes1$，奇次项映到 $x^{2n+1}\otimes t$。虽然 $t$ 的所有几何点取值都为一，$1,t$ 在这个代数中仍线性独立（$t-1\ne0$）。因此余作用不变性恰使奇次项系数为零，故不变量环为 $k[x^2]$。若仅看唯一的几何点，把它当作平凡群，则会错误得到整个 $k[x]$。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

由指数条件知单子恰为三坐标非负且总次数偶数的整数点。最小正总次数为二，其六个指数对应 $x^2,y^2,z^2,xy,xz,yz$，均不可分解，因为两个非零允许指数的总次数至少四。任意总次数 $2n\ge4$ 的单项式可以从其变量的多重列表中任取两个，分出一个二次单项式，余下总次数仍为偶数 $2(n-1)$；归纳后全部由二次项相乘，故不存在其他不可分解指数。坐标环的函数域超越次数三（有限指数格覆盖保持维数），而不动点余切空间以这六项模极大理想平方为基，切空间维数六，因此该点奇异。

</div>

## 第六十三章习题解答

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

格指数为八。由 (63.1)，若 $m_K=(s,t)$，则 $s=1$、$3+8t=1$，所以 $t=-1/4$。故高度函数为 $h(x,y)=x-y/4$，最小正整数倍使 $m_K$ 整数化的是四，亦可由 $8/\gcd(8,1-3)=4$ 得到。$K$ 不是 Cartier，但 $4K$ 是 Cartier，说明典范指数确实可能小于格指数。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

这里高度函数为 $h(x,y)=x$，原始射线之间高度一格点依次为 $(1,0),(1,1),(1,2),(1,3),(1,4)$。插入中间三条射线，相邻行列式全为一，故光滑；各新增射线高度一，典范差额均零，由 63.3 的必要性，这也是唯一的光滑保典范扇面细分。三条例外曲线组成链，每条自交 $-2$、相邻交数一、其他交数零，所以矩阵为
$$
 \begin{pmatrix}
 -2&1&0\\1&-2&1\\0&1&-2
 \end{pmatrix}.
$$

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

$m_K=(1,-1/5)$，高度一条件为 $x-y/5=1$，即 $y=5(x-1)$。锥的高度一截面是从 $(1,0)$ 到 $(2,5)$ 的线段，其上整数点的 $x$ 坐标只能为一或二，故仅有两个端点。任何保典范细分必须使用高度一射线，所以不能新增任何射线。然而原锥格指数五，不光滑，故没有光滑保典范扇面细分。插入 $(1,2)$ 时该向量原始且在原锥内部，高度为 $1-2/5=3/5$，典范差额为 $3/5-1=-2/5$。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

第一、第二射线要求 $m_K$ 的前两个坐标为一，第三要求 $1+1+2t=1$，故 $m_K=(1,1,-1/2)$，典范指数二。向量 $(1,1,1)$ 是原锥内部格点：可写 $\frac12 e_1+\frac12 e_2+\frac12(1,1,2)$，且为原始向量。高度 $1+1-1/2=3/2$，新增除子的典范差额为 $1/2$。这只是典范除子变化的计算；判断细分后是否全局光滑需要另外检验所有新极大锥的射线格指数，不能由某个差额的正负单独推出。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

左侧基 $w_-=(0,1),w_0=(1,1)$ 的对偶字符为 $m_x=(-1,1),m_y=(1,0)$。验证 $m_x(w_-)=1,m_x(w_0)=0$，$m_y(w_-)=0,m_y(w_0)=1$。右侧基 $w_0,w_+=(2,1)$ 的对偶字符为 $m_{\bar y}=(-1,2),m_{\bar x}=(1,-1)$。它们分别是 $2m_x+m_y$ 和 $-m_x$，故坐标变换确为 $\bar y=x^2y,\bar x=x^{-1}$。中间曲线左图 $y=0$，右图 $\bar y=0$；其余法线丛生成元之比为 $x^2$，次数二，取对偶后法线丛为 $\mathcal O_{\mathbb P^1}(-2)$，自交数负二。

</div>

## 第六十四章习题解答

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

对 $(1,0),(2,5)$，向量 $(1,1)=\frac35(1,0)+\frac15(2,5)$，系数均严格在零和一之间，且原始。插入后两个行列式为 $\det((1,0),(1,1))=1$、$\det((1,1),(2,5))=3$。对后一个锥，$(1,2)=\frac13(1,1)+\frac13(2,5)$，同样在半开平行体内部且原始。第二次插入给 $\det((1,1),(1,2))=1$、$\det((1,2),(2,5))=1$。下降过程为五拆成一和三，三再拆成一和一，最终三个锥全部光滑。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

最终射线依次为 $(1,0),(2,1),(1,1),(0,1)$，相邻行列式均为一。对 $(2,1)$，邻向量之和 $(1,0)+(1,1)=(2,1)$，故其 $b_i=1$，可以删除。对 $(1,1)$，在未删除之前邻向量之和为 $(2,1)+(0,1)=2(1,1)$，故系数二，暂不能直接删除。先删除 $(2,1)$ 后，$(1,1)$ 的邻向量成为 $(1,0),(0,1)$，系数降为一，也可删除，最后只剩原光滑锥。其两个原始基向量正是第一象限单子中全部非零不可分解元素。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

将射线依次取为 $(1,0),(1,1),(1,2),(1,3),(1,4)$，每对相邻向量行列式为一。因此任意非零格点都可在其中某个相邻锥用这两个格基向量作非负整数线性组合。若系数和大于一则可分解，否则它就是某个列出的向量。再取整数线性函数 $\ell(x,y)=x$，它在这五个向量上全部取一，且在原锥任意非零格点上为正整数、至少一。故每个列出的向量都不可能分解为两个非零格点。五者恰为全部不可分解元素。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

直接删除 $w_i$ 后，新锥指数
$$
 \det(w_{i-1},w_{i+1})
 =\det(w_{i-1},3w_i-w_{i-1})=3.
$$
所以不再光滑。对于左侧本来光滑的锥，相邻基 $w_{i-1},w_i$ 的和 $z=w_{i-1}+w_i$ 是原始格向量（在该格基下坐标 $(1,1)$）。插入后两新锥行列式仍为一，因为 $\det(w_{i-1},z)=\det(z,w_i)=1$。而新射线的邻向量之和正是 $z$，对应系数一，故它可以再删除；这相当于在光滑点吹起后逆向恢复原图。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

$(1,1)=\frac25(1,0)+\frac15(3,5)$，故在基本平行体内部且原始。插入后的指数为一和 $\det((1,1),(3,5))=2$。第二个锥中可插入 $(2,3)=\frac12(1,1)+\frac12(3,5)$，它为原始格向量，且两侧指数分别 $\det((1,1),(2,3))=1$ 与 $\det((2,3),(3,5))=1$。完整序列为 $(1,0),(1,1),(2,3),(3,5)$。两个中间系数分别由 $(1,0)+(2,3)=3(1,1)$、$(1,1)+(3,5)=2(2,3)$ 得到三、二，均不能删除，故细分已最小。

</div>

## 第六十五章习题解答

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

$b=5,a=2$，从 $(p,q)=(5,3)$ 开始，$c_1=2,r_1=6-5=1$，下一对为 $(3,1)$，$c_2=3,r_2=0$，故负连分数 $[2,3]^-$。由 $w_0=(1,0),w_1=(1,1)$ 得 $w_2=(1,2),w_3=(2,5)$。两条例外曲线交矩阵为
$$
 Q=\begin{pmatrix}-2&1\\1&-3\end{pmatrix},
 \qquad \det Q=6-1=5.
$$
与原锥格指数五一致。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

$b/(b-a)=7/4=2-1/4=[2,4]^-$，第一余数 $2\cdot4-7=1$，第二步终止。序列为 $(1,0),(1,1),(1,2),(3,7)$，其中末向量由 $4(1,2)-(1,1)$ 得到。高度函数 $m_K=(1,-2/7)$，故两个新增向量高度分别 $5/7,3/7$，差额分别 $\delta_1=-2/7,\delta_2=-4/7$。代入
$$
 \begin{pmatrix}-2&1\\1&-4\end{pmatrix}
 \begin{pmatrix}-2/7\\-4/7\end{pmatrix}
 =\begin{pmatrix}0\\2\end{pmatrix}.
$$
右端恰为 $(c_1-2,c_2-2)$，验证了线性递推。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

$k=1$ 时值为 $2=(1+1)/1$。若长度 $k$ 的值为 $(k+1)/k$，则再在外层加一个二，所得 $2-k/(k+1)=(k+2)/(k+1)$，归纳即得。分数已最简，故 $b=k+1,b-a=k$，从而 $a=1$。各商皆二，使 (65.7) 右端全零；由负定交矩阵可逆性，差额唯一为零。也可由射线 $(1,i)$ 均具有高度一直接验证。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

先计算 $[2,4]^-=2-1/4=7/4$，故 $[3,2,4]^-=3-4/7=17/7$，所以 $b=17,b-a=7,a=10$。从 $(1,0),(1,1)$ 逐步递推得 $(2,3)=3(1,1)-(1,0)$、$(3,5)=2(2,3)-(1,1)$、$(10,17)=4(3,5)-(2,3)$。交矩阵为
$$
 Q=\begin{pmatrix}-3&1&0\\1&-2&1\\0&1&-4\end{pmatrix}.
$$
行列式 $-3(8-1)-1(-4)=-21+4=-17$，绝对值为格指数十七。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

分数 $5/2=3-1/2=[3,2]^-$。最小序列为 $(1,0),(1,1),(2,3),(3,5)$，交矩阵 $Q=\begin{pmatrix}-3&1\\1&-2\end{pmatrix}$。差额系统
$$
 -3\delta_1+\delta_2=1,\qquad
 \delta_1-2\delta_2=0
$$
给 $\delta_2=-1/5,\delta_1=-2/5$。独立地，高度函数 $m_K=(1,-2/5)$，在 $(1,1)$、$(2,3)$ 上配对为 $3/5,4/5$，减一后恰为 $-2/5,-1/5$，与解一致。两个系数均介于 $-1$ 与零之间，且因商三不等于二，均不为零，解消不是保典范的。

</div>

## 第六十六章习题解答

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

格同态 $\varphi(a,b)=a$。目标正射线逆像为半平面 $a\ge0$，目标负射线逆像为半平面 $a\le0$，目标零锥逆像为纵直线 $a=0$。源扇面为四象限及全部面；满足映入正射线的源锥包含右侧上下象限及其面，支撑正好为右半平面；负射线同理给左半平面；零锥对应两条相反纵向射线和零锥，支撑为纵直线。故对目标所有锥均满足 (66.3)，投影适当。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

字符 $s$ 的拉回为 $xy$，对应格映射 $\varphi(a,b)=a+b$。目标正射线的逆像为 $a+b\ge0$ 的半平面，而源扇面的支撑只有第一象限，且所有源锥都映入正射线。取 $v=(-1,2)$，其像为一，确实在目标正射线，却不在源支撑中，违反 (66.3)。相应 $K=k((t))$ 点为 $(x,y)=(t^{-1},t^2)$，目标 $s=t$ 延拓至 $k[[t]]$，但源 $x=t^{-1}$ 不属于 $k[[t]]$，所以源的 $\mathbb A^2$ 点不能延拓。这是适当性的直接反例。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

目标扇面为强凸锥 $\tau$ 的全部面。每个源锥的像包含在 $\tau$ 的某个面内，因而整个源实格的像包含于 $\tau$：源扇面完备，锥并为 $N_\mathbb R$。另一方面 $\varphi_\mathbb R(N_\mathbb R)$ 是线性子空间，若含非零 $v'$ 就同时含 $-v'$，违反 $\tau$ 的强凸性。所以实格映射为零，整数格映射也为零。此时任一目标锥（均含零）的逆像都是整个 $N_\mathbb R$，所有源锥都符合 (66.1)，其支撑也确为整个 $N_\mathbb R$。故态射适当；它是源结构态射复合目标环面单位元的闭点嵌入。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

取 $\mathbb P^2$ 三条射线为 $e_1,e_2,-e_1-e_2$，标准仿射图的锥是 $\operatorname{cone}(e_1,e_2)$。令目标锥 $\eta=\mathbb R_{\ge0}(-e_1-e_2)$。格恒等下其逆像就是 $\eta$，而源扇面中包含于 $\eta$ 的只有零锥，支撑为 $\{0\}$，故 (66.3) 失败，开嵌入不适当。相应一参数点沿向量 $(-1,-1)$ 在射影平面其他边界图有极限，但在这一个仿射图中没有极限。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

格实化 $\operatorname{diag}(2,3)$ 将每个坐标象限及每条轴保持，目标第一象限的逆像是完整第一象限，源细分的支撑恰覆盖它；对目标两条正坐标射线以及零锥，相关源子扇面也完整覆盖各自逆像。因此 (66.3) 成立，态射适当。但第五十二章的有限性判据要求源扇面恰为目标扇面的逐锥逆像，而这里多了 $(1,1)$ 内部射线和两个满锥，故不有限。事实上新增射线的轨道闭包是完整曲线，并映向目标满锥的零维轨道；适当态射允许这样的正维纤维，有限态射不允许。

</div>

## 第六十七章习题解答

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

两个普通吹起图坐标环分别为 $k[x,y,y^3/x^2]$ 和 $k[x,y,x^2/y^3]$。第一图的正规化锥满足 $2u\le3v'$，由 $(0,1),(3,2)$ 生成，格指数三；第二图满足 $3v'\le2u$，由 $(1,0),(3,2)$ 生成，格指数二；两者都奇异。Newton 多面体为非负象限中 $u/2+v'/3\ge1$ 的部分。字符 $xy$ 指数给 $1/2+1/3=5/6<1$，故不整于理想；$xy^2$ 给 $1/2+2/3=7/6\ge1$，故整于理想。显式地 $(xy^2)^2=x^2y^4$ 属于 $I^2$（能被 $x^2y^3$ 整除），所以后者也满足首一整方程。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

新射线为 $(2/2,2/2)=(1,1)$，正规化吹起就是光滑原点吹起的扇面。原 $I$ 中的单项式必须被 $x^2$ 或 $y^2$ 整除，而 $xy$ 不满足；但是 $(xy)^2=x^2y^2\in I^2$，故 $xy$ 整于 $I$。Newton 多面体为 $u,v'\ge0,u+v'\ge2$，对应全部格点单项式生成理想 $(x^2,xy,y^2)=(x,y)^2$。任意次数至少二的单项式含有这三种二次因子中的一种，证明这些生成元已给该全部格点理想。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

对配对方向 $(u,v')$，三个函数为 $4u,u+v',4v'$。$4u$ 最小时需 $3u\le v'$，此时 $u\le v'$ 自动成立，所以对应锥由 $(0,1),(1,3)$ 生成。$4v'$ 最小时是 $3v'\le u$ 的锥，由 $(3,1),(1,0)$ 生成。$u+v'$ 最小时需 $v'\le3u$ 且 $u\le3v'$，对应中间锥由 $(3,1),(1,3)$ 生成。由此新增射线为 $(3,1),(1,3)$；按从横轴到纵轴的次序，三个新锥行列式绝对值为 $1,8,1$。中间锥指数八，故正规化吹起不是光滑曲面。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

冗余指数 $(2,2)$ 是旧指数 $(2,0)$ 加 $(0,2)\in S$，也可由另一旧指数作同样表达，故属于原 Newton 多面体。所有非负配对方向中，新函数 $2u+2v'$ 不可能严格小于 $\min(2u,2v')$；只有在 $u=v'=0$ 时与最小值相等。因此其 (67.2) 的锥仅为零锥，不引入新的极大锥。凸包加非负象限后仍是 $u+v'\ge2$ 的原 Newton 多面体，故 (67.7) 的所有正规化 Rees 次数分量完全相同。事实上添加的是属于原理想的生成元，普通理想本身已经未变，这也与上述计算相符。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

整于 $I^2$ 的判据为 $u/3+v'/2\ge2$。对 $x^2y^2$，此值为 $2/3+1=5/3<2$，故不整；对 $x^3y^2$，值为 $1+1=2$，故整，它实际上已经属于 $I^2$（是两个生成元 $x^3,y^2$ 的积）；对 $x^5$，值为 $5/3<2$，也不整。所需具体整方程可取 $Z-x^3y^2=0$，其常数系数 $-x^3y^2$ 属于 $I^2$。这个例子还强调“整于 $I^2$”不是只检查原 Newton 多面体 $P_I$，必须使用 $2P_I$。

</div>

## 第六十八章习题解答

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

三角形面积 $A=5$。三条边格长分别为 $5,2,\gcd(5,2)=1$，所以 $B=8$。由 Pick 定理 $I=5-4+1=2$。直接看严格内部不等式 $x,y\ge1$ 且 $2x+5y<10$，只有 $y=1,x=1,2$，故实际内点为 $(1,1),(2,1)$。Ehrhart 多项式为 $L_P(n)=5n^2+4n+1$，分子 $h_P^*=1+(8+2-3)z+2z^2=1+7z+2z^2$。系数和十等于面积的两倍。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

全部格点为 $(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)$。四个三角形可取
$$
 \begin{gathered}
 \operatorname{conv}((0,0),(1,0),(0,1)),\qquad
 \operatorname{conv}((1,0),(2,0),(1,1)),\\
 \operatorname{conv}((0,1),(1,1),(0,2)),\qquad
 \operatorname{conv}((1,0),(1,1),(0,1)).
 \end{gathered}
$$
各自两边行列式绝对值一，交于边或顶点，覆盖原三角形。因此面积为二。没有严格内点，边界点为六个，Pick 给 $0+6/2-1=2$。剖分有 $V=6,B=6,T=4$，边数为六个边界边和三个内部边，共九，故 $V-E+T=6-9+4=1$，且 $3T=12=2E-B$。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

该菱形是 $|x|+|y|\le1$。四个顶点为全部边界格点，严格内部只有 $(0,0)$，故 $B=4,I=1$。Pick 得面积 $1+4/2-1=2$，Ehrhart 多项式为
$$
 L_P(n)=2n^2+2n+1,
$$
其 $h^*$ 分子为 $1+(4+1-3)z+z^2=1+2z+z^2$，与 55.5 的直接分层计数一致。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

两边向量 $u=(1,0),v=(1,3)$ 的行列式绝对值为三。$p=(1,1)=\frac23u+\frac13v$ 在半开基本平行体中，且系数和一，因此是三角形斜边上的非顶点格点，证明不空。三边从 $(0,0)$ 到 $(1,0)$、从 $(1,0)$ 到 $(1,3)$、从 $(1,3)$ 到 $(0,0)$ 的格长分别为一、三、一，故 $B=5$。面积 $3/2$，由 Pick 得 $I=3/2-5/2+1=0$。幺模三角形数为 $2A=3$，具体可将原点与竖边上每一对连续整数点连接。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

任一二维凸多边形至少有三个顶点，每个顶点都是边界格点。只有三个边界格点且没有内点，就意味着恰为格三角形，其所有格点恰是三个顶点。由 68.2 它必幺模；或者 Pick 直接给面积 $0+3/2-1=1/2$，故两边的整数行列式绝对值为一。三维中的 Reeve 四面体 $\operatorname{conv}(0,e_1,e_2,(1,1,h))$、$h\ge2$，没有非顶点格点（41.3），但三条边向量行列式绝对值为 $h>1$，所以二维论证不能不加限制推广到三维。

</div>

## 第六十九章习题解答

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

选择包含 $m/n$ 的幺模三角形 $\Delta=\operatorname{conv}(v_0,v_1,v_2)$。则 $(m,n)$ 是升高向量 $(v_i,1)$ 的非负实组合。而升高矩阵行列式的绝对值与三角形两顶点差向量的行列式绝对值相同，等于一。因此其系数是非负整数 $a_0,a_1,a_2$，且由高度有 $a_0+a_1+a_2=n$。去掉高度坐标，得到 $m=a_0v_0+a_1v_1+a_2v_2$，正好是 $n$ 个 $P$ 格点之和，满足 IDP。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

当 $h=3$，
$$
 (1,1,1)=\tfrac23 e_1+\tfrac23 e_2+\tfrac13(1,1,3)+\tfrac13\,0.
$$
系数和为二，非负，故它属于 $2P$。第四十一章已说明 $P\cap M$ 只有四个顶点；也可直接检查第三坐标 $z$：若 $0<z<3$，顶点 $(1,1,3)$ 的重心系数 $z/3$，其余两坐标为整数所以至少一，导致三非零顶点的系数和至少 $2-z/3>1$，不可能；$z=0,3$ 只给四顶点。两一次格点的第三坐标和只能为 $0,3,6$，不可能为一，所以没有一次分解。另一方面维数为三，$k=2$ 满足 69.4 的上界，故 $2P$ 具有 IDP，也就是每个 $m\in 2nP$ 的格点能写成 $n$ 个 $2P$ 格点之和。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

把 $m=(m_1,\ldots,m_r)$ 看成一张包含 $m_i$ 个单位向量 $e_i$ 的多重列表，共 $\sum_i m_i\le nk$ 项；再添加 $nk-\sum_i m_i$ 个零向量，将列表总长度补至 $nk$。随意分成 $n$ 组，每组恰含 $k$ 个向量。每组之和具有非负整数坐标且坐标和至多 $k$，所以属于 $kP\cap M$。全部组相加恢复 $m$。这证明标准格基本单纯形的每个正整数倍均满足 IDP，展示了具体多面体可能远早于一般维数界。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

严格支撑条件使 $P_D$ 成满维格多边形并使所有一次截面给出闭嵌入。由上一章的幺模三角剖分（或 69.4 取 $r=2,k=1$），$P_D$ 满足 IDP，故截面环的各次单项式都是一次截面的乘积；一次生成的齐次坐标环因此等于整个截面环 $R(P_D)$。后者由饱和单子正规性（41.3）是正规整环，所以该嵌入即射影正规。若没有一次生成，齐次坐标环可能只是整个截面环的真子代数；后者正规并不能直接推出前者正规。这就是需要 IDP 的具体逻辑步骤。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

在以所有格点作顶点的空单纯形剖分中，每个升高格点可分解为一个余项 $p$ 加若干高度一的格点。五维时余项高度 $h\le4$，且 $h=0$ 时余项为零。因此任何升高格点均由高度不超过四的元素相加得到，$R(P)$ 由次数至多四的分量生成。对于 $(m,12)$，列表中高度一元素的个数恰为 $12-h$。将余项 $p$ 与其中 $4-h$ 个合在一起，得到第一个高度四的点；剩余元素个数 $(12-h)-(4-h)=8$，分为两组，每组四个相加，各产生一个高度四的格点。三点空间分量都属于 $4P\cap M$，且总和为 $m$，所需分解完成。

</div>
