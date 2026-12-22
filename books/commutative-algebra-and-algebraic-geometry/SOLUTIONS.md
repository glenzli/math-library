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
